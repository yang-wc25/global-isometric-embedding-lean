# Uniform radial bounds from the prescribed tangent cometric

`exists_reference_family_tangent_cometric_radial_sublevel_guard` starts
with the smooth prescribed metric g, the material-point map x, and the
reference equation R with its normal surjectivity and dimension hypotheses.
Its initial analytic chart, inverse readout and nonvanishing original
quadratic germs are inputs. The proof takes its implicit family ψ from a
single application of the native angular sublevel theorem. The mark x(p₀)
fixes the tangent trivialization, the continuous linear map A(p) reading
g there, and the cometric G(p)(ξ) = ξ(A(p)⁻¹ ξ). The material subset P′
keeps x(p) inside that chart.

A separate application of the native cometric coefficient theorem uses
the same g, x, tangent chart and projective linear coordinate map.
Pullback by the first projection makes those coefficient readings smooth
on V₀ × W. The implicit family is smooth there by restriction from
U × W. For any compact material set T contained in V₀, the original
angular closed ball K stays inside W and T × K lies in the interior of
V₀ × W. No replacement of the chart, ball or radius is needed.

Fixing T and an angular-model Haar measure μ selects the angular
constants C₀, ε and positive integer N. For each compact positive radius
set I, the uniform forward estimate supplies a common positive mRad
with mRad ≤ r² for every r in I. For any product
model Haar measure η it then supplies B₁,b before the choices of p,
the original normalized quadratic Q and t. The angular estimate holds
for 0 < t < ε, and both radial estimates hold for 0 < t < mRad ε with
the same exponent 1/N. The ambient Hausdorff restriction uses the exact
image of I × K under (r,z) ↦ r • ν(p,z). The comparison is one-sided.

The angular model remains nontrivial as required by the native angular
theorem. Empty I and T are permitted. A physical residual R, its
surjective normal derivative and reference-germ condition still require
geometric construction. The output measures do not specify sampling
density, independence across labels or a global embedding.

## Independent verification

The verifier matched 109 project and pinned-package sources and 108
prerequisite objects. The two direct inputs were the independent fresh
native-angular consumer built against the repaired finite-readings
dependency, and the independent fresh uniform forward radial theorem.
Their common dependencies have matching source and object digests.

Lean 4.35.0 compiled the exact source
`921462b247f1724bfb9564f8135228f6a55bac3aebf3a8dd0b114ce753c7e716`
in a fresh output directory and queried the sole public declaration.
Both commands exited 0 in 10.566 seconds. The deep-term native query
shows the entire type through the final intrinsic image estimate, and
its axiom list contains exactly `Classical.choice`, `Quot.sound` and
`propext`. The actual source header matches the preimplementation
`DAG.md` header character for character. The source invokes each of
the three planned producers once. The independent object SHA-256
`b8d4ea64f7baf02567053b4cfbb1c06303339ffcab1d2db0d7dc873c88eee875`
agrees with the author result. The five original files are in
`Logs/independent/`. The raw query has SHA-256
`7d1f6c59c9168cf0ab71c75190e553cb12ab9195c57de1307bdde39d60beda9f` and the receipt has SHA-256
`ce1acf9a7302cef4a8845ed54cd24d1e15b1e11f6eb85a924986ab30f1beed44`.



## Aggregate verification

The explicit Lake build completed 3,204 jobs in 18.597 seconds,
and the default build completed 2,608 jobs in 5.184 seconds.
The standalone strict query completed in 3.416 seconds and its raw
output has SHA-256 `a7dce4d5340de0dad31d95f5c7e62a7d9b8520a9ce1e0e6ffb0c86c8e041c059`. All three commands returned exit code 0.
Every one of the 1 requested names appears once with the three standard
axioms in the standalone query. All 87 input SHA-256
hashes and Git blob identities agree before and after the commands and in
the independent readback.
