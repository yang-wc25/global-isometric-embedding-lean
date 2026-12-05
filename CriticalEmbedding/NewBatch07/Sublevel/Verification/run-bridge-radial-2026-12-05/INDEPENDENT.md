# Independent check of the bridge and radial gate

All 14 recorded commands exited zero. The gate checked the Lean version, built five mathematical modules and their combined check explicitly, built the repository root, and ran six strict Lean checks. I matched the six source SHA-256 values against the current files, checked the command logs and confirmed all ten reported dependency revisions against their pins. The gate records the UTC interval `2026-12-05T19:42:09.855090+00:00` to `2026-12-05T19:42:58.670169+00:00`.

The ten independent axiom outputs in `strict-ChecksBridgeRadial.log` agree with the five-module declaration manifest and `axioms.json`. The nine native strict receipts in `../strict-bridge-radial-success/` each match their current source SHA-256 and the bytes recorded in the corresponding log. Their check modules queried eight bridge declarations, two radial declarations, all ten together and all 129 cumulatively. Each of the 129 distinct public declarations reports exactly `Classical.choice`, `Quot.sound` and `propext`. The cumulative scope contains 123 theorems and six definitions in 45 mathematical modules.

## Reachability and source boundaries

I parsed both the reporter's raw stdout and its formatted dependency JSON. They denote the same graph. I followed type and value dependencies from all 129 roots. This reached all 147 local bodies, comprising 141 theorems and six definitions, and all 1,736 external leaves. There are 205 distinct directed local edges. Every local body has status `inspected`, every external leaf has a defining module, and `unavailableValues` is empty. The 134 nodes of the earlier 119-root graph agree field for field with their new records. The 13 added nodes are the ten public roots, two named private helpers for evaluating a stripped polynomial head and obtaining the ordinary chart germs, and one generated proof node for the top coefficient.

The uniform radial theorem directly uses the specialized degrees, the tail-invariant coefficient, the evaluation identity and the earlier bivariate area bound. Both ordinary chart theorems directly use their actual chart-germ helper and the corresponding compact immersed Hausdorff comparison. These links connect the supplied data to their consumers. The underlying physical sampling law and paper-specific determinant/Hessian data remain separate obligations. Subsequent sampling, mixed-power and parameterized-area candidates are outside this gate. Earlier failures retain their own source and log receipts.

| Artifact | Independently recomputed SHA-256 |
|---|---|
| Gate summary | `edb585154d8a8984616b3ba5102baeca3364eeb61557efc40a953ef2fa701cd8` |
| Strict ten-root output | `6303676630d2c955f95cb0c5e6acf2f9c58d9eb0ed93fd0d087224ae16f91248` |
| Native strict 129-root output | `8e1d6b513d513fc80b8c160ad15e6cf55fade002f9e972b5cd7b8fda86b18ccb` |
| `../DependencyReport129.lean` | `03d5e8d59153789f973fa5a5c664931daa5195ec080a2630f80b4277d79cd2d4` |
| Raw dependency output | `42f38b82bf2495a4463ef99fdc254d8f56caa177b8eebfca8c9c14f982b4960d` |
| Formatted dependency JSON | `cbf29ab567a257f534a03e5a5a5245b7daa3aa1c246238c2324720a24d3c0e1b` |
