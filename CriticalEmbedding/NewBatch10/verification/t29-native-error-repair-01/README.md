# T29 repair of the first actual native error

The existing T29 producer failed at line 58:8 while rewriting the ENNReal conversion of its already-proved real distance bound. The build exited 1 and the producer's axiom report contained sorryAx. Both subsequent query commands exited 1 on a missing producer .olean, before any type or axiom query ran. evidence.json preserves the actual receipt, full log, request, response and original source reviews.

The new 4,542-byte producer replaces only original lines 57–61. It instantiates ofReal_mul at the actual two real factors, then composes the conversion of the constant and natural power. The 593-byte frozen declaration, Taylor estimate, arbitrary set, all regularity/actual-jet assumptions and strict dimension inequality are unchanged. No nonzero or strict-positivity side assumption is added.

The two-example Checks file and public/private queries remain byte-identical at verification/t29-native-original-inputs-01/. They are referenced by exact existing paths and identities in the manifest and are not copied again. A future fixed commit includes both the new producer and these retained inputs.

After publication and full readback, use the existing Issue #2 service: overlay the revised producer and retained Checks at their canonical paths, build both, then run the retained two queries. Preserve real exits and complete types/axioms. This is a diagnostic request using the current service; historical strict, default-build and direct/formal paired gates still require their own actual evidence. A successful ordinary run must not be relabelled as the missing twelve gates.

No revised native result exists when this packet is created. T29 remains UNACCEPTED, historical B10 names remain 107, and Theorem 1 is open. The original failed producer and busy72 history remain preserved.
