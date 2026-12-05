# Publication and full readback: first group

Published on main as
`d75ef15b3be1ffb308fd2a1b7c8320c2634090d1`, parent
`d3e8ba0e8e62c52473125ca63c3c8f55901abd39`, tree
`cb1023d691c00d403f7d65a5a6d81e8e89c76fbf`.
The update used exactly that parent as expected_sha and force=false.
The compare API confirmed one commit and 64 added files, all under
CriticalEmbedding/NewBatch06/. No branch or other owner's path was changed.

The immutable commit's 64 files were fetched in full and compared with the
actual submitted UTF-8 contents and their Git blob hashes. The ten Lean
source files and final build/axiom logs preserve their exact bytes.
The cache-download progress log originally contained carriage returns;
the text serialization normalized those line endings. That difference is
explicitly recorded in logs/cache-signature-serialization.json, and the
original bytes remain reconstructible from logs/cache-signature-original.base64.
It does not affect any source or proof/build result.

For independent postpublication compilation, the actual downloaded files
were put into a fresh repository snapshot alongside 691 verified public
baseline Lean/configuration files, with a separate initially empty local
build directory and the same pinned dependency cache. The downloaded
verify_first_batch.py then ran the following actual commands:

| Command | Exit | Elapsed |
|---|---:|---:|
| lean --version | 0 | 0.065 s |
| lake build CriticalEmbedding.NewBatch06.Checks | 0 | 32.226 s |
| lake build | 0 | 6.618 s |
| lean -j1 -DwarningAsError=true CriticalEmbedding/NewBatch06/Checks.lean | 0 | 4.186 s |

All ten source hashes were unchanged. The final fresh process printed 60
theorem axiom reports, whose union remains exactly propext, Classical.choice
and Quot.sound. The complete machine-readable receipt is
first-publication-readback.json; the full command outputs are under
logs/20261205T171218.600047Z-postpublication-d75ef15/.

This closes only the first helper-group publication/verification checkpoint.
The global embedding theorem is still open; later physical and spectral
consumers have separate verification records.
