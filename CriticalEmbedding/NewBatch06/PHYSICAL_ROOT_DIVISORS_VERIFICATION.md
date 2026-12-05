# Actual physical shifted divisors at one smooth time

H24 has exactly the H21 inputs. It calls H21 once, retains all its g,H,window,reserve,radius and smooth time witnesses, and calls H23 once on that same closed parameter ball. The actual signed values are evaluated on the same weighted operator at tau(p), with the ratio identity supplied by the hitting equation and the lower magnitude reserve supplied by the same physical spectrum clause. The arithmetic constant is chosen before the parameter and both occupation indices. This yields nonzero shifted divisors at the selected times only; it does not claim every time in the full continuous interval has the arithmetic reserve.

## Actual exact-name verification

| Command | Exit | Elapsed |
|---|---:|---:|
| versions | 0 | 0.065 s |
| lake-explicit | 0 | 7.568 s |
| lake-default | 0 | 1.730 s |
| strict-axioms | 0 | 2.241 s |

All commands used the pinned Lean4.35.0 and the original shared compiler lock. The explicit target and the default Lake build actually ran. The strict check was a fresh -j1 -DwarningAsError=true Lean process. Existing upstream Lake advice stays in the complete raw output. The default root only defines the unrestricted main theorem proposition; it does not prove Theorem1.

## Immutable checked sources

| Source | SHA-256 before and after |
|---|---|
| PhysicalRootDivisors.lean | `9a68d58e1c038258f4b26cccae1ce73ebde05171cc337c69a8308e50f942f20c` |
| PhysicalRootDivisorsChecks.lean | `cd046f6bfdaac3de3ae0379f219dd3d5a846b7f0108fed60a29e614c5f262e17` |

Exactly 1 full signatures and 1 transitive axiom queries matched the required declarations. The union is propext, Classical.choice and Quot.sound, with no missing or extra names.

Raw output: logs/20261205T203434.528916Z-physical-root-divisors-prepublication/.
Result SHA-256: `ddc2ae53addc9fa3b06ce045d32ffdb172f9b70dd756672f4d363a5c0c57b4c8`.
Strict log SHA-256: `f00cd5b007448c94931433edffc4748973a0be71d4e4c8b48016fb1b3ce5ab49`.
Independent review: PHYSICAL_ROOT_DIVISORS_AUDIT.md, SHA-256 `497bd9ada5d716b4df03dc5a549e0f734b15caa6e839a84c0527419518bb5680`.

Publication and downloaded rebuilding are recorded only after they actually occur. These exact-name scopes stay separate from H25/H26/H27 and from the unrestricted main theorem.


## Twelfth downloaded combined recheck

The same published declarations were included in the ten-name downloaded
combined recheck at commit 7170a6bf73ce656de91a95354f95de7cc25feb16.
See PHYSICAL_CLOSURE_VERIFICATION.md and the preserved first ENOSPC attempt.
The second attempt used a new empty build target; all four commands exit 0
(0.114 / 149.256 / 6.198 / 2.327 seconds), with only standard axioms.
