# Actual physical spectral input verification: H28, H29, H30

This scope proves three conditional input bridges. It does not construct the
original geometric opening or prove the unrestricted Theorem 1. The later
H31 same-witness aggregation is checked in the separate combined material scope.

## The proved interfaces

- H28 `mixedStressRiesz_left_reading` identifies the left functional on the
  actual Riesz pencil with the same left stress's mixed covector reading.
  Vanishing for every right covector is equivalent to the original contraction
  being zero. The target N keeps the original Hilbert assumptions and may
  be infinite dimensional; no prescribed metric, rank, row surjectivity or
  nonzero angular covector is introduced.
- H29 `fixedMaterial_spectral_input_germs` computes the actual X/F tables
  from primitive angular/right/left-frame germs. H25 and H26 are used once
  each, and the Fin2 coefficient label selects the given physical right
  reading. The central tables come from the same actual basis/reduction;
  they are not independently chosen matrices. The outputs are precisely
  the hX, hF and hmatch germs used by H30 and H24.
- H30 `exists_spectral_inputs_of_physical_crossing` keeps the given H19
  frame and its entire crossing certificate. Neighborhood idempotence
  gives a genuine host of centers for the supplied joint smoothness germs.
  One original quadratic-center call selects the same q and positive time
  inside the original delta. Existing actual Gram/compatibility identities
  and the all-complex-root conclusion of physicalCompatibility_simple_root
  produce the remaining H24 inputs. No new frame, sign or root is elected.

H29 and H30 allow an arbitrary real normed parameter P; H24 and H31 retain
the explicitly stated CompleteSpace P required by their smooth implicit
branch. The original physical/nullity/metric/chart identities remain
geometric call-site obligations, not typeclass placeholders.

## Preserved single-source attempts

H28 first Lake attempt really failed on the lexical token lambda-with-subscript;
the plan token `λ₀` is not a Lean binder identifier. Four occurrences were
quoted as `«λ₀»`, with no mathematical change. The repaired declaration is
731 bytes/SHA d68c0994885f5662d2c6a39bcb515bebe5d95019a5b11dec450ab0f983dffd11;
the original intended text is 715 bytes/SHA d45a27d92efe116e88d4d2be1532340139b86b0292e6a7a42eb0e2a236c058f8.
It is false to say the old text elaborated or that the two byte strings are
identical. The second runner failed on ENOSPC before starting Lean/Lake.
The third source batch truly passed Lake 4.738s and strict Lean 2.879s.
Original failed source and storage error are retained with the raw results.

H29 first strict failure concerned single-coordinate rewriting. The next
runner failed writing its log header on ENOSPC before Lean began. The
unchanged repaired source subsequently passed strict Lean in 3.466s.
H30 first strict run failed in 4.118s at Tendsto.prodMk: its target filter
was the product of neighborhoods. The source snapshot is preserved; only
prodMk was replaced with prodMk_nhds to target the pair neighborhood.
The repaired source passed strict Lean in 2.832s and its complete public
header is byte-identical to the planned 2542-byte declaration.

## Actual combined three-name gate

Log directory: `logs/20261205T211350.475487Z-physical-inputs-prepublication/`.
The actual four commands use the pinned compiler and original shared lock.

| Command | Exit | Seconds |
|---|---:|---:|
| versions | 0 | 0.064 |
| lake-explicit | 0 | 17.155 |
| lake-default | 0 | 5.761 |
| strict-axioms | 0 | 2.388 |

All four source hashes match before and after. Three complete signatures
and three actual native axiom queries contain only Classical.choice,
Quot.sound and propext. There are no missing or unexpected queried names.

Result SHA256: `c1dc2ef84c9bc2fe977d2dacb9147791290c7b4f94bb884696edd024303c5cc5`.
Strict raw log SHA256: `70d0ab7c1051ba14af81bf93f76865340d85ed7aeb74c63f612887304f404daa`.
Independent audit SHA256: `6cf72d8558388ff7d8792f08153f6d78d24398e8e3e6f1fc1252faefcbe967f7`.

| Checked source | SHA256 |
|---|---|
| MixedStressLeftReading.lean | `d49179025584782a34049eaa767f41c23bd43629dc372227a55ac87feda15e9d` |
| FixedMaterialSpectralInputs.lean | `6211c4637fa698f9a74d987e4b7ddf98460eadb1863e83903475b53df654829f` |
| CrossingSpectralInputs.lean | `b07e531d6d0f9acd1227f7f018bbfb7bc2ec00c1e2b915bf4325b6039c611ee5` |
| PhysicalInputChecks.lean | `f38a5a4d69d4fe33ed7356a99db3090c7e4c0326751624ff6e75169ab9b32820` |
