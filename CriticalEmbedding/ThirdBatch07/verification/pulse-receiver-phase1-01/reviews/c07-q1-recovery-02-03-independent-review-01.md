# C independent Q1 recovery control and two busy receipts

C read each new receipt in full, checked its digest, and re-read all four original waiting receipts. These are separate serial recovery attempts. Both requested the original dev 65040, inode 934756 with nonblocking exclusive flock. The busy path returned 75 for each wrapper. The actual receipts have zero commands and zero lock-acquired checks.

| Recovery label | UTC start and end | Bytes / Git / SHA256 |
| --- | --- | --- |
| 02 | 2026-12-06 23:48:33.646304–23:48:33.649108 | 9329 / bf152b00058734792cbfe1a43e4f61539f6f45a0 / a750113d4d24760ddae0d9ce08f2ce12ce6a88487a9a7de33bd3b7dd5df2194e |
| 03 | 2026-12-07 00:03:32.342458–00:03:32.344535 | 9898 / 7e97fe3a68df09fc9b33483dfd50f5e956f69a56 / 693d699ca2efa9429b7392e946dbd3f13e570c1c673ca47e34b5c84889bd0711 |

Attempt 02 changes only the label byte in the audited attempt 01 wrapper. Attempt 03 retains the three pinned producer/reader commands and appends one strict public type and axiom query. The final 13755-byte wrapper has Git b99d28c7c8ee188ab55bc5f218aec8c42395adc0. Its 377-byte query has Git 5dde678b6f4b4abdef831697d2447df7abfa675e and SHA256 fc4d4f68174fdc9de4044e8aeeba8bae172735e32b38e686177ac8852d817ab7. C reviewed the actual four-command design, source-and-execution-copy checks, inherited lock descriptor, original receipts, runners, full closure and runtime gates on both sides of each prospective command. The query uses pp.all and one million printer steps on the complete public type.

The first 03 design, a942ad26, could mistake an axiom line for the type and reject the familiar Lake repository status. The revised parser at 345c7804 separates the actual type from the trailing named axiom answer and recognizes only the exact two-line status prefixes for the nine previously observed packages, including their literal paths. The final one-line change adds Lean's empty-axiom wording. It still requires a distinct nonempty type beginning with the expected public name, rejects omission markers and unknown diagnostics, retains the raw log, and compares the two unique observed axiom sets against each other and the standard three allowed names. Type equality still requires independent inspection of the actual printed binders and target. Neither busy attempt reached any of these Lean gates.

The four original request receipt blobs remained af103457, 04abad90, 9bc14896 and 0594d034, all WAITING_FOR_LOCK with zero commands. Their original terminal outcomes remain UNKNOWN. The recreated private mathlib view is the verified new runtime context documented by the earlier 3709-byte installation review, Git d0622470. These two busy receipts supply no new kernel answer or theorem acceptance.
