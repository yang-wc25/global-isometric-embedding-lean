# Same-file adapter notes

All three supplied files are source fragments. They have no standalone import header and have not been executed.

## Open-domain contract

The 551-byte anonymous example has the same domain and codomain as the existing nonflat handoff: a finite-dimensional real normed E with finrank 2, an open U, any subset R, and the original f:E -> (Fin 1 -> Real). Its hR is an explicitly quantified three-conjunct assertion. The first conjunct supplies membership in U, the second the zero first derivative, and the third the nonzero second derivative.

The fixed Mathlib interface is ContDiffOn.contDiffAt in ContDiff/Defs.lean, lines 962-964 at 56a005855ea17e0b0958f73ec801ae140b0a1679. Its neighborhood argument is paid by IsOpen.mem_nhds. Smoothness only within R would not provide that argument. This adapter does not replace ambient smoothness by smoothness on the critical set.

Append the anonymous example only within a check copy that contains the private composite's declarations. Its qualified private name is available there. An external import of that private name is not a supported public interface.

## Alternative complete endpoint body

The 175-byte RHS can replace only the body of the same anonymous example in a separate check copy. It consumes the first two conjuncts of the old hR. The statement still carries all three conjuncts.

If an owner separately needs a contract whose hR has only x in U and Df(x)=0, the complete private endpoint has the right mathematical input. In that case the derivative projection changes from .2.1 to .2. A constant function on a nonempty set illustrates why the smaller hypothesis cannot provide a nonzero Hessian. No old nonflat contract is edited here.

## General target dimension

The 972-byte fragment goes before the existing end CriticalEmbedding.NewBatch10 in a T29 check copy. The producer itself, its two-check observer and their existing native preparation remain byte-for-byte fixed.

The first example consumes T29 for every m>=2 rather than repeating only the existing three-to-two case. The second uses existing Mathlib interfaces for maps to a subsingleton and empty-set membership. Both Mathlib.Logic.Function.Basic and Mathlib.Data.Set.Basic appear with matching source Git identities in the old 2,813-module inventory. Explicitly importing those existing sources in a later check copy is available if needed; this source fact does not validate present oleans or authorize substitution of the old runtime freeze.

These examples introduce no supported public declaration. Their role is to make the existing handoff's parameter substitutions reviewable before actual execution.
