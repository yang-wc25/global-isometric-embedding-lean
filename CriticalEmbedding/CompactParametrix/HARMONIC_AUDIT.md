# Independent audit of the square-zero Hilbert differential

Let $E$ be a complete real or complex inner-product space, and let $\delta:E\to E$ be a bounded linear operator with $\delta^2=0$. CP20 proves the energy identity for $D=\delta+\delta^*$ and identifies its actual kernel.

$$
\|Dx\|^2=\|\delta x\|^2+\|\delta^*x\|^2,
\qquad
\ker D=\ker\delta\cap\ker\delta^*.
$$

The first proof moves the adjoint across the inner product and obtains $\langle\delta x,\delta^*x\rangle=\langle\delta^2x,x\rangle=0$. Mathlib's norm formula for orthogonal vectors gives the identity over either scalar field. For the forward kernel inclusion, applying $\delta$ to $Dx=0$ gives $\delta\delta^*x=0$. Mathlib's kernel formula for $\delta\delta^*$ gives $\delta^*x=0$, and substitution gives $\delta x=0$. The reverse inclusion follows by addition. These proofs apply on Hilbert spaces of arbitrary dimension and allow arbitrary operator range.

The first independent example uses $E=\mathbb C$ as a real Hilbert plane with $\delta(x+iy)=y$. It proves $\delta^2=0$ and $\delta(i)=1$, then applies the energy formula using that operator's genuine real Hilbert adjoint. A second example excludes $i$ from the true kernel of $D$. At the other boundary, the third example takes an arbitrary bounded complex operator on the zero-dimensional Euclidean space. The empty coordinates force its square to vanish and its harmonic kernel to be the full space.

| Source | Source SHA-256 | Strict raw log | Raw SHA-256 | Exit and elapsed |
| --- | --- | --- | --- | --- |
| `SquareZeroHilbert.lean` | `10789bf9973b5215acc9c469ac8675814e7afe3b26d7e62600c5bd5509814a74` | `Logs/SquareZeroHilbert-degree_post20.log` | `9158505b70b6896fe8a6b41d36057132ca2e62c2a13c451e4d3ea61788e4b202` | 0, 2.624 s |
| `SquareZeroHilbertChecks.lean` | `cb1de62cd9cb3290e98f9ecae9eb65c6c5762d97b388550937dfa64b9bc6e175` | `Logs/SquareZeroHilbertChecks-degree_post20.log` | `34506595037990bf75abf811fd046756bcfb1bf07bc52e021473cc83c0885b0e` | 0, 2.277 s |

Both commands used Lean 4.35.0 and `-DwarningAsError=true`, with Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. The independent check matched the current source hashes to the receipts, recomputed the two raw-log hashes, and matched both exact printed names to the source queries. Each reported exactly `propext`, `Classical.choice` and `Quot.sound`. The interface was registered before implementation in Issue 1 comment `7443667955`.

The manuscript's concrete calculation still requires the Hardy/Koszul differential, its total-degree decomposition and exactness in each positive total degree. These two generic Hilbert theorems supply the energy and kernel steps of that calculation. The explicit combined consumer Lake gate is pending at this checkpoint.

## Completed explicit Lake gate

The explicit consumer build `Logs/selected-lake-parity_energy_lake21.log` has separate successful `Built` entries for `SquareZeroHilbert`, `SquareZeroHilbertChecks` and all five parity modules. Lake completed 2,684 jobs with exit zero in 27.947706 seconds. All 14 tracked project sources matched before and after execution. The independent check matched the two qualified square-zero theorem names and all nine further parity queries to the successful raw output. Each printed exactly the three standard axioms. The 12 module-format notices belong to the ordinary parity consumer and pre-existing P02 and project dependencies. The raw log has SHA-256 `5d4144cd14fa785058bf715bc93ba5124deb4e8f29492ee1b0ee71c4801d110f` and the JSON receipt has SHA-256 `5c0a6b9e46733623057c57eb62cf9a4b74c73b35c708a828184b86525f177a0f`.
