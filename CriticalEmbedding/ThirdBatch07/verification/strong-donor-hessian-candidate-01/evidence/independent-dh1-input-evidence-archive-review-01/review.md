# Independent check of the DH1 dependency archive

The complete 502810-byte gzip file and its 36665-byte manifest matched both advertised digests. The stream contains a single gzip member with CRC32 a0bffd84. It expands to a 2375680-byte ustar stream. Each of its 77 entries is an ordinary file with uid/gid/mtime zero, empty owner names and mode 0444. Paths are unique, relative, ordered and confined to the supplied set. All headers and data ranges are contiguous, with 2560 bytes of terminal zero padding.

The 76 selected originals total 2277050 bytes. The eight directories contain exactly the expected 24, 26, 4, 7, 6, 2, 4 and 3 files, matching the declared directory list. Every archived payload was compared byte for byte with its actual source path and its byte length, Git blob digest and SHA-256. The remaining member matches the external payload manifest. Seven embedded manifest/index maps account for 75 checked references. The three fixed Cli response texts and the phase-one announcement were also checked against their recorded readback identities.

All 77 members decode as UTF-8. A bounded scan of their contents checked signed URL parameters, HTTP credentials, credential-labelled literal assignments and selected token/key formats. It found no matches, including across the 15 literal HTTP URL occurrences. This gives no guarantee about unrecognised encodings. The independent checker was the only program executed. Source files preserved inside the archive were read as bytes. This review gives no Lean validation, Lake freshness or lock receipt.

The actual command returned chunk 855913, exit 0. Its complete returned object, including its stdout, is saved beside the checker.
