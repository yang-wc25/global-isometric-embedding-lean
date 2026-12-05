# Independent audit of continuous rectangular matrix symbols

On the normalized sphere in every positive complex dimension, three public declarations in `SphereMatrixToeplitz.lean` define the matrix Toeplitz operator, evaluate each row and prove compactness of the multiplication error. The source has SHA-256 `34bc08be70eb08db456f0a54b9561c52a13585e101cdceda3096c12ba728521b`. The inputs are actual bundled continuous functions with complex matrix values. For an I-by-J symbol and a J-by-K symbol the pointwise product has entries given by the sum over J in the indicated order. Each summand of the operator error is compact by the scalar M6e theorem, and H5's existing finite block result assembles them. The proof uses no invertibility, unitary-symbol or nonempty-index hypotheses. If the intermediate type is empty the sum and the resulting product are zero.

Two public declarations in `SphereTensorToeplitz.lean` transport the same ordered product and its compact error to the tensor of the Hardy space with each actual finite Euclidean factor. The source has SHA-256 `5aa38a1066a958bdc6f3cd809684b89d8dd8fea99ffa934e233908fd2538f30d`. CP15 identifies the finite tensor isometrically with the Hilbert sum. A continuous linear equivalence then identifies that sum with ordinary product coordinates for the block calculation. Cancelling the intermediate change of coordinates gives the tensor error as post- and precomposition of the original compact error by bounded maps. The local private abbreviation specializes Mathlib's ordinary pointwise `ContinuousLinearMap.sub` to the two tensor spaces. The public result remains exactly compactness of the difference of the bounded maps.

| Receipt | Exit | Tracked files | Raw SHA-256 |
|---|---:|---:|---|
| `m7a-strict-02` | 0 | 35 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `m7a-build-02` | 0 | 35 | `9656f16cac4d4959125736d7d065c6bfca41bbf24f79e65833d247d4e80f95fc` |
| `m7a-axioms-02` | 0 | 37 | `e942f2cf1f4bc20bf0e74585edbf322dfb4e5d458786b4bb699d69252e177ba2` |
| `m7b-strict-03` | 0 | 37 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `m7b-build-03` | 0 | 37 | `f916bf10323ad8ccaa819780175ffffeed0452767811fd62084681499fc0bba8` |
| `m7b-axioms-03` | 0 | 39 | `500a3203b110e577097495b077d2ce28110cf530819488737b8c502d0c56503f` |

I checked the raw log hashes and unchanged inputs for the six successful receipts. The explicit Lake builds completed 3167 and 3172 jobs. All five public names match the source, target manifests, queries and native outputs. Their closures contain exactly the three standard axioms. The retained failed M7a and M7b attempts include a diagnostic failure while specializing subtraction on tensor-valued continuous linear maps. The added specialization introduces no hypothesis and no custom axiom. Identification with a particular unitary symbol family and the resulting Fredholm index require further proofs.
