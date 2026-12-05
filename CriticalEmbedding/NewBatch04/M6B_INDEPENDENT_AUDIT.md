# Independent audit of holomorphic coordinate words

`SphereCoordinateWords.lean`, SHA-256 `ec2cfaf1e16366f713d87663065d227a3851f6bc7f67bde283df10ded16afead`, exports four declarations. The defining ordered product of continuous coordinate functions exists for every natural dimension. The three operator theorems use positive dimension and the corresponding actual normalized sphere measure. Their quantified vectors belong to the full closed Hardy subspace.

| Public name | Result |
|---|---|
| `sphereCoordinateWord` | The ordered product of sphere coordinates, with the empty product equal to one. |
| `sphereCoordinateWordMultiplier_mem` | Multiplication by the complete holomorphic word preserves the Hardy subspace. |
| `sphereToeplitz_coordinateWord_intertwines` | The existing unitary sends the compressed word action to the ordered coordinate-shift product. |
| `sphereToeplitz_mul_coordinateWord` | For any continuous left symbol and a holomorphic coordinate word on the right, the compressed product equals the composition of the two compressed operators. |

The almost-everywhere multiplier formula on ambient sphere L² proves multiplication of functions there. Induction then puts the right word's multiplier image in the Hardy subspace and identifies it with its projection. The left factor remains under the final projection for an arbitrary continuous symbol. In the unitary identity a prefixed coordinate acts by the corresponding shift on the left. The empty word acts by the identity. No use of the later multiplication-adjoint result or a compact-error hypothesis enters these identities.

| Receipt | Exit | Tracked files | Raw SHA-256 |
|---|---:|---:|---|
| `m6b-words-01` | 0 | 20 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `m6b-build-01` | 0 | 21 | `43d852b293704d45069298fae07698983a6175ec50227a9e5dc6187d498d84b4` |
| `m6b-axioms-01` | 0 | 21 | `91eb8573cb002fb99d6cc7403038cfd264da43f0ac2becdfd30aa10ba9f3d175` |

I checked each raw hash and each tracked before-and-after source hash against the files. The explicit Lake build completed 3153 jobs. The four distinct names match the source, plan, query and native output. The native closures contain exactly `propext`, `Classical.choice` and `Quot.sound`. These four results follow the sixth packet.
