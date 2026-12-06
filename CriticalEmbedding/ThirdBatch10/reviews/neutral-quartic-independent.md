# The complete old neutral coefficient on a fixed sample

I checked manuscript lines 2581–2594, 2832–2844, 3103–3127, 3142–3193, 3267–3288, 3353–3375 and 3518–3529 at the pinned revision. The convolution calculation below is consistent with the definition of E₄₀ in the paper. It introduces no new proof node or Lean declaration.

Take the actual old primaries and all their linear responses at the already selected sites. Attach one constant independent phase to each old label and its inverse to the complex-conjugate label. Let Xₖ, Yₖ and Zₖ denote the coefficients of the actual **derivatives** dX, dY and dZ at integer phase tag k. Terms with the same tag are added before computing the tensor. Differentiation in the material variable preserves each constant phase tag. Extend the real symmetric Gram pairing G complex bilinearly when applying Fourier convolution.

The old zero coefficient is

\[
E_{40}=G(Y_0,Y_0)+\sum_{k\ne0}G(Y_k,Y_{-k})
             +2\sum_{k\in\{\pm e_i\}}G(X_k,Z_{-k}).
\]

The first sum indexes both k and −k. Grouping each pair into a single representative would instead contribute twice its real part. The second sum only runs over signed primary labels because those are the only nonzero tags of dX. Y₀ includes the derivative of the old slow normal. The signs already present in the solutions for Y and Z remain in their coefficients.

For distinct old labels i and j, an interaction between i and −j can contribute to the mixed response at tag eᵢ−eⱼ. Its pairing with X at eⱼ produces a forcing at eᵢ for Z. The subsequent pairing with X at −eᵢ has total tag zero. The intermediate mixed response, the pure response at i, and their actual supports and envelopes still enter the final coefficient. A particular term may of course vanish if the packet supports are disjoint or the relevant polarizations cancel.

The elementary test is the product cos(θᵢ) cos(θⱼ) cos(θᵢ−θⱼ). Its eight signed exponential terms each have coefficient 1/8 and exponents (a+c,b−c) for a,b,c∈{−1,1}. Exactly two triples have zero total tag. Every coordinate lies in {−2,0,2}. Both Haar averaging and averaging over fifth roots independently in the two slots therefore give 1/4. This test checks the phase selection rule; it does not prescribe the value of a tensor coefficient at any actual site.

At the paper's fourth-order cutoff each old coordinate has absolute value at most four and each fine coordinate at most two. Fifth roots for each old coordinate and third roots for each fine coordinate select exactly the zero tag. Distinct nonzero integer tags can coincide on these grids, so all subsequent nonzero responses continue to use integer tags. The finite averaging is an algebraic projection on one fixed sample. It does not average sampled sites or draw a new fine sample.

The fourth-order coefficient of the **full** quadratic Gram G(dV,dV) contains G(dY,dY)+2G(dX,dZ), together with 2G(dY,dP), 2G(dX,dR) and G(dP,dP). The linear term also contains L(U). Thus E₄₀ is the old neutral block. The middle terms have one surviving fine tag, and G(dP,dP) has a genuine fine Hermitian zero contribution. The fine solver uses the same successful sites to fit −E₄₀/A₀; the primary amplitude is multiplied by √A₀ and the slow normal by A₀. Actual nonzero responses, remaining errors, and the operations producing these fields must retain their own support and estimates.

The velocity and full symmetric residual estimates must apply simultaneously to this one V, with its old and fine normals, cross terms and cutoffs. Transferring to the unsmoothed state also retains −2G(d(W−S_bW),dV) on its actual history. The convolution identity and the scalar check provide no quantitative bound on the derivatives of E₄₀, positive fitting, displacement or global embedding.
