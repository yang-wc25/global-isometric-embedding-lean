# Lossless evidence for independent attempt05

This archive contains the nine regular top-level text files of `attempt05`, the original executed runner and the existing independent audit. It preserves the bytes of the 13,659,526-byte import-view JSON and all four empty native stream files. The runner describes planned steps; its presence does not establish execution of those steps.

The independent `BroadQuadratic.SecondHost` command returned 0 after 221.65853293100008 s. Its 311,296-byte object was rehashed against the command receipt and is referenced in the index. The subsequent `BroadQuadratic.All` command reached its external timeout after 240.17136722399937 s; the Lean exit is null and both retained streams are empty. Attempt05 stopped there. The outer exit of 1 is the prior audit's recorded report from the root coordinator. No new Lean/Lake operation ran during archiving.

The original eight source contents and attempt01–04 remain in commit `6f35c247ea166a6eac10aa9b839dc17486d273d1`, under `CriticalEmbedding/NewBatch01/OpenFamilySublevel/Logs/ah41-native-progress-01/`. All eight independent source copies were checked against the earlier ledger. This archive contains no source candidate, binary object, view links, new RC record, resume or Lake payload.

## Reconstructing the original bytes

Read `archive-index.json` and `archive-members.json`. For every listed part in index order, first check its recorded size, Git blob ID and SHA-256. Remove exactly one final LF per part; concatenate the payloads and apply strict standard Base64 decoding. The resulting bytes must match the size and both digests of `evidence.tar.xz`. Decompress the one CRC64 XZ stream and compare the result with the recorded uncompressed tar identity. The USTAR member names must match the catalog in order, without duplicates, links or extra entries. Compare the size and both digests of every extracted member. Git blob IDs hash the ASCII prefix `blob <size>`, one NUL byte and the raw payload.

The local binary artifacts `evidence.tar` and `evidence.tar.xz` make independent verification convenient. Publishing the indexed Base64 chunks and metadata carries the full archive without having to publish these binary artifacts again. This is an evidence-only handoff. It establishes no result for either resume batch, any Lake gate or Theorem 1.
