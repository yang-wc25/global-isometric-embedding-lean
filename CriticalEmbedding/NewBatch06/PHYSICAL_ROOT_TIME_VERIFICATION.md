# Smooth selection of the same physical spectral time

H20 selects the same unique interior time from the quantitative residual estimate. That estimate supplies continuity of the selected branch; the original smoothAt_implicit_branch API gives smoothness. The ambient parameter space is explicitly complete, as required by that API. H21 calls H17 once and H20 once on the same actual weighted ratio, then halves the produced radius so every point in the returned closed ball is interior to the smooth open host. The same g,H,q,L,R,eta,c,C and residual certificate are retained. The time at the central parameter equals the original t0 by the existing uniqueness equation. No new root, frame, physical family or target is selected.

## Actual exact-name verification

| Command | Exit | Elapsed |
|---|---:|---:|
| versions | 0 | 0.064 s |
| lake-explicit | 0 | 9.412 s |
| lake-default | 0 | 2.034 s |
| strict-axioms | 0 | 2.074 s |

All commands used the pinned Lean4.35.0 and the original shared compiler lock. The explicit target and the default Lake build actually ran. The strict check was a fresh -j1 -DwarningAsError=true Lean process. Existing upstream Lake advice stays in the complete raw output. The default root only defines the unrestricted main theorem proposition; it does not prove Theorem1.

## Immutable checked sources

| Source | SHA-256 before and after |
|---|---|
| SmoothBracketTime.lean | `26de4ba9937ecede2657b15070f18ca32f46f02c1c89ee9b5f78e91783735128` |
| PhysicalRootTime.lean | `5fcc95a1295dd30ac3fe9fb61e5a34440e25dab95f469e88f22f3e91996f3c92` |
| PhysicalRootTimeChecks.lean | `45877036569be96c1e209e378d2547e9871e4eb1bebdc2a9b71c44ae2ff2fa75` |

Exactly 2 full signatures and 2 transitive axiom queries matched the required declarations. The union is propext, Classical.choice and Quot.sound, with no missing or extra names.

Raw output: logs/20261205T202829.643133Z-physical-root-time-prepublication/.
Result SHA-256: `f02707625aaebe48d41ec52045e98fa88e938154d5208bf75999446894344ad9`.
Strict log SHA-256: `a92ffcffa6a614aaa1a2cb1b6abecdc2f8be4711dc5e4f9c3ff62bcb9b6de264`.
Independent review: PHYSICAL_ROOT_TIME_AUDIT.md, SHA-256 `694458a431bc4416efea0f31b4c36f764cd1f06e72a1826a23d54cd519e8f78d`.

Publication and downloaded rebuilding are recorded only after they actually occur. These exact-name scopes stay separate from H25/H26/H27 and from the unrestricted main theorem.

## Preserved first failure

The first H20 strict attempt exited1 and remains in logs/attempts/20261205T195337.187992Z-SmoothBracketTime.log. Its local CLM equality, branch-definition and composition inference errors were repaired without changing the planned statement. The second H20 strict attempt and the first H21 strict attempt succeeded before the combined gate above. No failed attempt is counted as success.


## Twelfth downloaded combined recheck

The same published declarations were included in the ten-name downloaded
combined recheck at commit 7170a6bf73ce656de91a95354f95de7cc25feb16.
See PHYSICAL_CLOSURE_VERIFICATION.md and the preserved first ENOSPC attempt.
The second attempt used a new empty build target; all four commands exit 0
(0.114 / 149.256 / 6.198 / 2.327 seconds), with only standard axioms.
