# Independent audit of the actual sphere Toeplitz operators

The three M5 production modules give a continuous linear map from continuous sphere symbols to bounded operators on the sphere Hardy space. Each operator is the compression of multiplication on the normalized sphere L². Its norm is bounded by the supremum norm of the symbol. For each coordinate, the M4 unitary takes this compression to the original normalized weighted shift on the coefficient Hilbert space.

## Production scope

All public names use namespace CriticalEmbedding.NewBatch04.

- **SphereMultipliers**. `sphereSymbolMultiplier`, `sphereSymbolMultiplier_coeFn`, `sphereSymbolMultiplier_norm_le`. Source SHA-256 `22c82acf41374e8b1a90eb0b7ee0e419a7914ab4404a3754e98726f1d1b45e78`.
- **SphereToeplitz**. `sphereHardyProjection`, `sphereToeplitz`, `sphereToeplitz_apply`, `sphereToeplitz_norm_le`. Source SHA-256 `4ddf0f304736056499d2fcef87bd1fa984d8e0e7d9b95a457aa035bad4742270`.
- **SphereCoordinateShift**. `sphereSymbolMultiplier_coordinate_polynomial`, `sphereCoordinateMultiplier_mem`, `sphereToeplitz_coordinate_intertwines`. Source SHA-256 `d7d4caec568d7f4feb5a207a219856dc9df07b29ddf51b274bfefc33b8fe33ef`.

The multiplier maps a continuous complex symbol to its actual L∞ class for the M2 sphere probability, then uses bounded complex multiplication L∞ × L² → L². The representative equality holds almost everywhere. The pointwise supremum norm and the L² norm inequality give the constant one.

The ambient projection is the star projection onto the M4 closure of the polynomial image. In the compression, precomposition fixes the inclusion of that closure, and postcomposition fixes the orthogonal projection with codomain the closure. Thus its ambient value equals the projected product. Contractivity of the orthogonal projection and the multiplier bound yield the stated operator norm.

Multiplication by one coordinate carries the actual L² class of a polynomial p to the actual class of Xⱼp. On the dense polynomial image this agrees with the coefficient-side conjugate via M4 and N2. The continuous maps extend to the same ambient value on every Hardy vector, which proves membership in the closed submodule. Orthogonal projection fixes that vector, giving the public coordinate intertwiner on the full Hardy space.

All ten statements assume positive complex dimension and use the same sphere probability. For a constant symbol c the representative formula and compression imply c times the identity. In one complex variable the coordinate intertwiner gives the unilateral shift, including its action on the constant basis vector. These two consequences are boundary checks. The ten public endpoints above contain the coordinate transport and supremum-norm bound; identification of all polynomial compressions or compactness of general semicommutators requires further work.

## Verification evidence

| Receipt | Exit | Tracked source hashes | Raw log SHA-256 |
|---|---:|---:|---|
| `m5a-multipliers-02` | 0 | 14 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `m5a-axioms-01` | 0 | 14 | `616c063189a7f4d8d26ef95a1059cb66f538a95d6f79eae4107d38eca5977b1a` |
| `m5b-toeplitz-02` | 0 | 17 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `m5b-axioms-01` | 0 | 17 | `62e121200bb850686ad529d3e6d3f2272b25a38a2c6d0fb5d297a05ea2ec2342` |
| `m5c-shift-01` | 0 | 18 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `m5-all-01` | 0 | 19 | `c663550f012df38f403a67941d06d80a96175f1161f3687f89e02304ac5a2f5a` |
| `m5-axioms-01` | 0 | 21 | `062ba3f6c3dadc5f3adb57654e6342319bba159122af0f37b682d8dd8a40adfe` |

Every before-and-after source digest in these receipts agrees with the independently recomputed file. The combined Lake build completed 3151 jobs. The three source files, the target manifest, the ten queries and the ten native outputs have identical public names in identical order. Each native closure contains exactly propext, Classical.choice and Quot.sound. The separate multiplier and compression audits queried three and four of those same names, respectively. M5 belongs to the subsequent work after the fourth package.
