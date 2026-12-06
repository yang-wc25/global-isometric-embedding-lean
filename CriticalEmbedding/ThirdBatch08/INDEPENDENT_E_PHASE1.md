# Independent review of the real change of two ordered physical columns

I checked the proposed public declaration `CriticalEmbedding.ThirdBatch08.phaseRowGram_real_change_signed_ratio` and the three anonymous numerical specifications against the original physical contraction and the original signed-root definitions. The producer specification has 728 UTF-8 bytes, SHA-256 `00125684e9d8a5eb23551f5070bfff047ffab2d73719c9a2ccb184d6b265ee45` and Git blob `388dce8f6364c4873dbf15b9006107ccc42ccac0`. The checks specification has 1,554 bytes, SHA-256 `1443159f2eef73a53b6f6022c47980caf7b53bc92b982468071bfd4fb393bbf5` and Git blob `79223c580be4e59d5fc871cc47f5e011fe5efd1d`. Both full files, including their final line feeds, match the two code blocks in the six-node plan whose Git blob is `aa43dcb3fbb7e15c43e95eb675be8200fc91955d`.

## Readings and signed roots

The original B06 definition is $T=(2i)^{-1}(X^*F-F^*X)$. Its Hermitian property holds for every pair of actual rectangular tables. Nodes 1 and 2 use B06's existing simultaneous right congruence with $P$ the complexification of one real matrix $A$. The skew-symmetric real matrix $\Im T$ has zero diagonal, so the $(0,1)$ entry of $A^\mathsf{T}(\Im T)A$ is $\delta\Im T_{01}$ for $\delta=\det A$. Node 3 gives $\det T'=\overline{\det P}\det T\det P=\delta^2\det T$. In particular $d'=\delta^2 d$ for $d=\Re(\det T)$. The determinant of $\Re T$ would give a different reading even in the B06 fixture. Both entry identities retain their meaning for singular $A$.

Nodes 4 and 5 use the actual convention $\lambda_\pm=2(a\pm\sqrt{a^2+d})$ and $r=\lambda_+/|\lambda_-|$, with $a=\Im T_{01}$. The sole strict scalar premise $d>0$ gives $\sqrt{a^2+d}>|a|$, hence positive numerator and strictly negative lower root. The transformed radical is $|\delta|\sqrt{a^2+d}$. For $\delta>0$ the ordered roots scale by $\delta$. For $\delta<0$ the ordered pair becomes $(\delta\lambda_-,\delta\lambda_+)$ and the new ratio is $1/r$. The algebra therefore needs only the ambient `Fintype`, $d>0$, and $\delta\ne0$. Calling these the spectrum of a generated physical wave still requires the graph and weighted-Gram identification at the call site.

Node 6 joins the three conclusions. In the B06 fixture $H=iI$, $F=HX$, and $T$ has rows $(1,i),(-i,2)$. The real transition with rows $(2,1),(0,1)$ produces rows $(4,2+2i),(2-2i,3)$, with determinant $4$ and ratio $3+2\sqrt2$. The reflection flips the cross reading and yields $3-2\sqrt2$. Each check is specified to consume the new ratio conclusion with the old fixture independently identifying the initial Gram. The complex upper shear with rows $(1,i),(0,1)$ has complex determinant $1$ and sends the identity Gram to that fixture, changing the ratio from $1$ to $3+2\sqrt2$.

## Why both tables matter

Take the same $X$ with rows $(1,i),(0,1)$ and $F=iX$. Keep $X$ fixed and replace only $F$ by $FB$, where $B$ has rows $(1,0),(1/2,1)$. Both right transitions have determinant one. Direct substitution yields the Hermitian Gram with rows $(1,1/2+i),(1/2-i,2)$, so $a=1$ still, while $d$ drops from $1$ to $3/4$. Its ratio is $(11+4\sqrt7)/3$. The transformed data even satisfy the new actual graph equation $H'X=FB$ with
$$
H'=iXBX^{-1}=\begin{pmatrix}-1/2+i&i/2\\ i/2&1/2+i\end{pmatrix}.
$$
This symmetric Hessian has imaginary part with eigenvalues $1/2$ and $3/2$. Thus positive physical graphs on both sides still need an identification of their two tables by the same real transition to apply this theorem.

## Local use and ownership

A common transition along the particular opened curve and a positive determinant on its germ identify the two physical ratio germs. For a negative determinant the reciprocal germ has derivative $-r'/r^2$ and reciprocal center. Only the determinant sign near that point matters. Continuity and a nonzero determinant at the center suffice to keep the sign after shrinking. These statements impose no global orientation on the material manifold and do not construct the common transition, the opened wave or its sampled law. A nonzero determinant at the center by itself supplies no derivative identity between unspecified germs.

I checked the B06 congruence, physical-pair restriction, Hermitian result, ambient pullback, spectral roots and existing example, together with the saved supplementary Issue 1 records 757–781 through `7463295683`. B06's original arbitrary complex congruence, its result for one selected plane curve, and the other teams' Gram projection and fast Gram claims cover different statements. I found no conflicting declaration or claim for this oriented right action in that intake. A fresh coordination check precedes registration. This review concerns the complete source specifications and mathematical dependencies. The E sources, native run, axiom query and Lake acceptance remain future work at this stage.
