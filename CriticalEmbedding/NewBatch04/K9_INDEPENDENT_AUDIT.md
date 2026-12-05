# Independent audit of the joint sign action

`HardyDegreeInvolution.lean` exports seven declarations, starting with multiplication of the normalized Hardy coefficient at exponent α by the real sign determined by its total degree. Its SHA-256 is `bc5a662f87fe118bc95a3d7430d6a002140fe0f91bd5248ccc84efff17ba1c71`. The diagonal has norm at most one, is self-adjoint and squares to the identity on the full coefficient space. Each actual coordinate shift raises the degree by one and therefore anticommutes with the diagonal.

`HilbertKoszulJointInvolution.lean` exports seven declarations, with SHA-256 `5ae81ad7eddafa7ff30e7295b406abc1c192cff07c1af501f262dafa4f7c0e07`. The joint action tensors the Hardy sign with the actual exterior sign. Its two commuting factors are the lift of the Hardy diagonal and the K8 exterior grading. Each factor anticommutes with the differential, so their product commutes with it. Self-adjointness of the joint action gives commutation with the genuine adjoint differential, hence with the Dirac operator. The joint action squares to the identity, commutes with the exterior grading and fixes the specified vacuum. In dimension zero both factors are the identity and the contraction sum is empty.

| Receipt | Exit | Tracked files | Raw SHA-256 |
|---|---:|---:|---|
| `k9a-degree-02` | 0 | 3 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `k9a-build-01` | 0 | 4 | `0c2a41ece4deeb5759d1942fad65059b97c25677a0dabb4822cc6c171a27f996` |
| `k9a-axioms-01` | 0 | 4 | `ea5b6bbc47b552945d0a1c7ea3f29f19015f2f0d93b8a8ca45f49eba2436815a` |
| `k9b-joint-01` | 0 | 18 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `k9b-build-01` | 0 | 19 | `b1ff1f02ae53d02224f11a38d7d40c1fcb569fc2a70343f577eac5e05313c194` |
| `k9b-axioms-01` | 0 | 19 | `d6bf2f3ad144e065e29dbd0195f7ffdf7a9e6d8ec8f60287ff8b3aa7ec9672a4` |

I checked the hashes in all six successful receipts against the source and raw output. The actual builds completed 2515 and 2883 jobs respectively. The native lists match the 14 public names and their target manifests. Each closure reports exactly `propext`, `Classical.choice` and `Quot.sound`. The first K9a strict attempt exited one and remains recorded. These results concern the coefficient Hilbert representation. Identifying it with pullback by the antipodal map on the realized sphere Hardy space and evaluating the equivariant Fredholm index require further theorems.
