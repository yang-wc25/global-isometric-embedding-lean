# Independent readback for Q1 and R5 through R9

I fetched the archived producers and independent readers from CriticalEmbedding/ThirdBatch07/verification at 027b19be8b36afdcbde5a73579d4473a52e154d5. The later Q1 repair source and the older failing source were read separately. I checked the complete mathematical type against each corresponding anonymous consumer from the line after the declaration keyword/name through the end of the goal, stripping only the trailing proof delimiter. The byte lengths below omit the final LF. I independently extracted each single-producer type/axiom query from PendingPublicQueries.lean.source.txt at 45dbfae573a194353791b0b3eb0d51562c5ab8de.

| Node | Producer Git | Reader Git | Equal type body (bytes/Git) | One-producer query (bytes/Git) |
| --- | --- | --- | --- | --- |
| Q1 | 33eaf074 | b9d9c770 | 1887/969c86f8 | 377/5dde678b |
| R5 | 290ed4a6 | dceeec86 | 1970/f34effe6 | 430/e66714da |
| R6 | 0ad4f75d | f8dce899 | 1320/64683c74 | 430/9982b665 |
| R7 | dc33b716 | c1b7b55b | 1895/adae3b48 | 412/8368d135 |
| R8 | 56b25307 | 9839056e | 1262/0e3ec371 | 440/8f0e9893 |
| R9 | 78386809 | 5866cb90 | 3414/1c53ae62 | 415/0b269f96 |

The Q1 candidate to materialize is verification/q1-attempt02-completion-01/repair/attempt03-candidate.lean.source.txt, 10,440 bytes, Git 33eaf074a13defb53ba6b0dc749a034cc70ad748. Removing exactly the old line 101, two spaces followed by <;> ring and a newline (11 bytes), from the 10,451-byte 2327eae3 source produces the entire repaired file. The historical [0,1] build/strict receipt belongs to the old source. The unchanged independent reader application supplies all 41 explicit arguments. R6's 9,498-byte producer is also the exact producer attached to the 7,205-byte [0,0] receipt 42cbd1f5. Those two exits establish the prior producer gates alone.

R5 differentiates the physical product with one term for each of mask, transport and coefficient data. The signed fast field is the one subtracted from the derivative of that same position. R5 uses physical grade J+1; R6 uses grade J for the three material fields and the actual derivative of the fixed phase in the fast field. Both choose H before M, P, R or the three old widths. Each independent call has eight explicit outer arguments, and the full expected result determines the implicit fibre dimensions.

R7 retains the finite packet's full Gram, including cross-row terms. R8 gives a grade-J+1 budget for the same position using true finite-grade material inputs. R9 chooses its common constant before material prices and scales, expands that position in a fixed fibre basis, and uses the support inclusion of each scalar coefficient in the support of its mask. On active overlaps all required transported basis vectors are orthogonal to the donor. Q3 and R7 are then evaluated on the same position and fast field. The cancellation of the normalized main Gram uses positive mu and the derivative of the actual scaled position on O. Both old mixed pairings remain in the final target.

Each standalone query imports its producer and carries the complete named type and axioms commands. Transitive prerequisites still apply. This fixed readback contains no verified independent reader or standalone query execution for these six candidates, and no producer completion for R5, R7, R8 or R9. It supplies no new canonical source, native command, kernel output or acceptance. The 10 public theorems and 5 definitions previously accepted are unchanged.
