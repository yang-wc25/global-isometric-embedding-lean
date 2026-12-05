# Independent review of the shifted divisors at the physical hitting time

The theorem takes the complete real normed parameter space and the physical inputs of the smooth hitting-time theorem. The explicit inputs and assumptions agree byte for byte. Its entire 4,488-byte declaration before the proof matches the recorded plan, with SHA-256 `3f04b5ece1d3d6faab1e8dce493d56f2240a746ba9d5cd3d37b25fa54d3590f1`.

One call to the smooth hitting-time theorem gives the continued compatibility root g, the Hessian H, the interval [L,R], endpoint and spectral bounds, the closed parameter ball and its smooth time τ. For every p in that ball, τ(p) belongs to (L,R). Evaluating the retained spectral assertions at this same time gives m(p)<0 and c<|m(p)|. Here m(p) and λ₊(p) are the literal signed roots computed from Z(p,τ(p)), where Z uses the weight from this H and the column chart from this g. The hit equation gives the ratio λ₊(p)/|m(p)|=q+√2 by definition of `spectralRatio`.

The proof applies the shifted-occupation theorem once to these two functions and the same closed ball. Its one positive ε therefore works for every such p, every positive integer denominator, every integer numerator and both natural occupations. At the hit the absolute shifted combination has lower bound cε/(u+1)² for every pair (u,v). On the whole time interval the original derivative floor, positive and negative spectral bounds, smoothness, endpoint margins, uniqueness and residual estimate continue to use the same witnesses. The arithmetic floor concerns the selected time τ(p). The available lower bound decreases with u.

## Individual compilation

The first direct Lean invocation with warnings treated as errors exited 0 in 3.281 seconds. The matching initial, final and independently computed source SHA-256 was `9a68d58e1c038258f4b26cccae1ce73ebde05171cc337c69a8308e50f942f20c`. [Production strict compile](logs/attempts/20261205T202830.848313Z-PhysicalRootDivisors.log)

## Full verification

The version check, explicit Lake build, default Lake build and fresh strict Lean check all exited 0 in 0.065, 7.568, 1.73 and 2.241 seconds. The production and check digests agreed with the report before and after compilation. The check file SHA-256 was `cd046f6bfdaac3de3ae0379f219dd3d5a846b7f0108fed60a29e614c5f262e17`.

The raw strict log contains one full signature and one axiom report for `CriticalEmbedding.NewBatch06.exists_uniform_physical_shifted_divisor_reserve`. Its axioms were `propext`, `Classical.choice` and `Quot.sound`. The report SHA-256 is `ddc2ae53addc9fa3b06ce045d32ffdb172f9b70dd756672f4d363a5c0c57b4c8`. The strict log SHA-256 is `f00cd5b007448c94931433edffc4748973a0be71d4e4c8b48016fb1b3ce5ab49`. [Verification report](logs/20261205T203434.528916Z-physical-root-divisors-prepublication/result.json) · [Fresh signature and axioms](logs/20261205T203434.528916Z-physical-root-divisors-prepublication/strict-axioms.log)
