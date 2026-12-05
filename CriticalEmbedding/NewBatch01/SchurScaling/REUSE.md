# Applying fixed-reference Schur scaling

Use `CriticalEmbedding.NewBatch01.rankQSchur_smul_and_pivot_iff B₀ C ha`
when a nearby actual operator `C` is multiplied by a nonzero real scalar.
Its first field transfers the invertible-pivot hypothesis in either
direction. Its second field gives the literal identity
`rankQSchur B₀ (a • C) = a • rankQSchur B₀ C` in the same
kernel-to-normal-complement space. It applies even when the pivot is
singular. Only the source needs to be finite dimensional.

Multiplication by the unit `Units.mk0 a ha` is a continuous linear
equivalence of the fixed reference range. Both top blocks are
postcomposed by this equivalence. Mathlib's `inverse_equiv_comp` for the
totalized inverse cancels those two factors. The lower blocks contribute
the remaining scalar to the residual. The proof uses the unmodified
reference range section throughout.

In the moving Gram chart use `B₀ := M₀` from the chosen central Schur
calculation and `C := L p (ξ (p,z))`. The Gram-unit operator is the
positive scalar multiple `a (p,z) • C` given by AH33. Thus the raw and
normalized charts have the same pointwise pivot condition and Schur zero set,
with the same fixed reference and material kernel coordinates.
