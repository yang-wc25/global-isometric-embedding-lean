# Review clarifications for the master-carrier handoff

## The actual chart and both slots

Let chi be the actual smooth material parameterization from the physical coordinate buffer Omega into M, and let psi_i be each manifold phase used by FourPartMean. Use phi_i=psi_i composed with chi in R9 and x=c+s*y. The chain rule identifies d(phi_i)_x(v) with d(psi_i)_(chi x)(d(chi)_x(v)), and similarly for w. The native angle is phi_i(c+s*y)/s; its affine factor s cancels the division by s. Thus FourPartMean's physical master Gram at chi(x), evaluated on the actual slots d(chi)_x(v), d(chi)_x(w), and divided by mu^2 is the scalar evaluation of the same R9 unit fast Gram for that axis. This identification requires the elected axis to have unit length where that scalar Gram is read. The complete main Gram also retains the actual cross-axis and weak/master pairings.

For derivatives through grade J, establish this identity on the open native buffer O, or in the germ of every point of S together with the required regularity on O. A pointwise identity only at S cannot identify its derivatives. No chart derivative is silently declared constant: the phase budgets concern the actual composite phi_i, and the other field budgets concern their actual chart representatives.

The position identification uses the uncentered native map F(chi(c+s*y))/s, as in the paper at line 2125. Centering that map changes it by a constant vector and leaves its derivatives and metric unchanged. A literal identity of centered positions requires the corresponding center term; it is not claimed by the master-row formula.

## Which constants must precede C

In the original handoff, "Price this family before C" refers to a fixed coefficient dimension, a fixed finite phase family and its compact/open chart data, so that the existing R9 theorem can choose Lambda from those data. It does not require all raw field prices M_i and P_i to precede C. The leading H^3*B0^2/C^2 term separately needs an actual donor scalar budget B0 that is uniform before C. Establishing that uniformity for the signed good-copy coefficients is a geometric/coefficient input, not a consequence of the displayed denominator.

The remaining prices multiplying t or mu may depend on C, but must be uniform over the later scale choices and the same installed family in the order documented in the existing H6 handoff. R9 treats mu and t independently; it does not turn a mu term into a t term. The paper's special choice A<=1 and t_i<=1 supplies mu<=t_last. The exact signed R9 field and its complete original price stay unchanged.

These clarifications add no premise to a frozen Lean declaration and no new declaration or proof acceptance. They record how the actual physical data have to instantiate the existing interfaces.
