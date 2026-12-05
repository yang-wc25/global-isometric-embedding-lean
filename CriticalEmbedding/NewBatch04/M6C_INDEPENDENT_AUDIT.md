# Independent audit of adjoints and exact mixed sphere symbols

`SphereNormalSymbols.lean`, SHA-256 `44848ac78c15776e59f07da8fb32938eb71340cb3e8f195998c3488108cd30b9`, proves three operator identities on the actual positive-dimensional sphere. I fetched the CP21 producer and its checks independently at commit `8b64fcae5097893c918758075c4a1e99a55d1535`. The full 1631-byte and 2661-byte files match Git blobs `4c92f11e771071e5bcf9ba3817c8b6b28e71c19a` and `43060abbb32f3a71b0e27a3a9fbdfe5fd10d30c4`. The public producer takes an arbitrary measure and an essentially bounded scalar symbol. Its actual local Lake prerequisite completed 2976 jobs.

The first theorem `sphereSymbolMultiplier_adjoint` specializes that producer to the normalized sphere measure and identifies the conjugated L∞ function by almost-everywhere equality. The second theorem `sphereToeplitz_adjoint` uses the orthogonal projection and inclusion of the actual closed Hardy subspace. Their Hilbert adjoints are one another, yielding the compression of the conjugated multiplier. Completeness follows internally from the closed polynomial range. The final theorem `sphereToeplitz_normalMonomial_intertwines` treats the mixed continuous symbol formed by the conjugated word indexed by β times the holomorphic word indexed by α. M6b supplies the exact product law for this right factor. Under the original Hardy unitary the resulting ordered operator is the adjoint of the β shift word composed with the α shift word. Empty lists satisfy the same identity.

| Receipt | Exit | Tracked files | Raw SHA-256 |
|---|---:|---:|---|
| `m6c-normal-02` | 0 | 22 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `m6c-build-01` | 0 | 23 | `6cf471576bf8a747c39984143498728a51553a0856a827d3dbbbe234e2179d99` |
| `m6c-axioms-01` | 0 | 23 | `50fd6614c3a4591db8c788a7731500913e488442014910f6a88de8310e2a127b` |

I recomputed the raw and unchanged input hashes. The explicit Lake build completed 3155 jobs. The three public names, target list, query and fresh native output agree, and every reported closure consists of `propext`, `Classical.choice` and `Quot.sound`. Attempt 01 timed out during definitional equality for the concrete projection. The final proof applies the same adjoint-of-compression identity through a private lemma before specializing it. These results follow the sixth packet.
