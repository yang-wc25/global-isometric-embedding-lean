# Audit of the varying-Gram finite ray menu

`mixedStress_gram_family_contDiffOn` fixes the projective identification e
and its induced homogeneous coordinates L. The moving quadratic G is tested
by its actual coefficient functional in these coordinates. Applying that
functional to the products of coordinates of L ξ recovers the original scalar
G(p)(ξ). Joint smoothness of the coefficients and σ on an arbitrary O gives
joint smoothness of this scalar. Positive definiteness at points of O gives
positive square root and nonzero denominator at each such point. The proof
therefore gives joint smoothness of the actual normalized covector ν on O
and uses AH11a for the original pencil-kernel and homogeneous-reading
identities. O need not be open for this statement.

`exists_persistent_gram_unit_mixedStress_ray_menu` takes an open O, a
nontrivial angular space and a compact angular guard at a reference parameter.
The hypotheses concern angular analyticity of the raw chart only in that
reference fiber and nonzero raw germs for every nonzero homogeneous quadratic.
At a point of that guard positivity gives a positive definite quadratic on
the whole fixed fiber. An arbitrary neighboring angular point consequently
has a nonzero normalization multiplier, so a vanishing normalized germ
would force a vanishing raw germ for the very same original quadratic.
The fixed coefficient norm is preserved exactly by using q = Q composed with
the inverse of L. Applying AH10a to L ν yields a single open material
neighborhood, common finite menu of unit rays, maximum order and strict
positive floor. The chosen ray and order may depend on the parameter,
quadratic and angular point. Order zero and an empty guard are both allowed.
No angular analyticity of perturbed slices or joint material analyticity is
assumed. The finite menu is a local conclusion for the supplied chart and
Gram families and its order need not be uniform across all such families.

## Independent verification

Both sources were strictly recompiled into a fresh prefix with their previous
objects excluded. The full signatures and axiom sets were printed by a third
command importing just these two modules. All three commands returned exit
code 0 in 8.263 seconds. Each public declaration depends exactly
on `Classical.choice`, `Quot.sound` and `propext`. The two source logs are
empty. The five original files are in `Logs/independent/`. The full kernel
log has SHA-256 `bef10d5ce6b1956e7678c24043af5888942955bb8d89688c2b4abc5f4e15625a` and the independent receipt has
SHA-256 `141da2cf512089dc8eab6f6e47216bd8e6d2f4a48c9c1f963ca0e605aa98b3da`. The two source hashes were unchanged.


## Aggregate verification

The explicit Lake build completed 2,939 jobs in 13.211 seconds,
and the default build completed 2,608 jobs in 1.876 seconds.
The standalone strict query completed in 2.780 seconds and its raw
output has SHA-256 `97fcc79efd336aaf6a96cea16f24755411b15bdf2e9f75f712db4c681d1ae239`. All three commands returned exit code 0.
Every one of the 2 requested names appears once with the three standard
axioms in the standalone query. All 73 input SHA-256
hashes and Git blob identities agree before and after the commands and in
the independent readback.
