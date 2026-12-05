# Independent review of the physical chart and plane election

## A real plane parameter and a complex chart parameter

The real parameter τ changes the left coefficient pair from (a,c₀) to (a,c₀+τc₁). Its selected center solves a spectral ratio equation in a specified real interval. After fixing a left pair, the independent complex parameter z changes the right mark from b to b+z·conj(b). The derivative of the spectrum with respect to τ and the complex derivative of compatibility with respect to z occupy different spaces.

For the given real-linear maps X,F on the right space, the same ordered real pair b₁,b₂ determines the complex physical columns and both contraction tables. In the first table, an entry with indices v,w pairs the second covector column at bᵥ with the first position column at b𝓌. The other table interchanges the left columns. Their difference at the same right input equals the (0,1) entry of the ordinary-transpose pairing Ω=XᵀF−FᵀX. The Hermitian pairing on the same columns is T=(XᴴF−FᴴX)/(2i).

Writing h(z) for the compatibility-chart entry, its constant term is h(0), its quadratic coefficient is conj(h(0)), and its linear coefficient is −4·Im T₀₁. Thus Ω₀₁=0 and Im T₀₁≠0 give a simple zero at z=0, unique among finite complex z. The affine chart omits the conjugate right mark at projective infinity. As an independent sign check, use H=iI, X with rows (1,i) and (0,1), and F=HX. The resulting chart gives h(z)=−(1+z)²+(1−z)²=−4z, agreeing with Im T₀₁=1. The Lean theorem `PhysicalElectionChecks.imaginary_hessian_compatibility_chart` proves this identity for every complex z by direct matrix calculation.

## The table choice and the center

For the same X,F on all left columns, the real forms A,B are the real and imaginary parts of Ω and J is the imaginary part of T. Ω is skew-symmetric and T is Hermitian, so A,B,J are alternating. Under simultaneous complex conjugation, Ω becomes conj(Ω) and T becomes −conj(T). The triple (A,B,J) is therefore multiplied componentwise by (1,−1,1). These units preserve independence of the three evaluations at the same real vector.

The plane election starts with rank(Re T)≥9 and a vector g giving independent evaluations. Inertia selects either the original pair of tables or their simultaneous conjugates. The retained table choice, the transferred independence at g, and the positive subspace of real dimension at least five feed one call of the upstream frame theorem. This produces a,c₀,c₁ with S(a,a)>0 where S=Re T. The proof uses c₀ in the positive subspace and permits a to lie anywhere in the ambient space. At τ=0 the two cross readings vanish, so the common discriminant d(0)=S(a,a)S(c₀,c₀) is strictly positive.

The center theorem receives all three frame vectors and their raw readings. It selects l,r,q,η and a real center inside (l,r), retaining the endpoint margins, the single solution on [l,r], the inverse error bound and the derivative floor 1/√d(0). At every τ in [l,r], one real pair matrix P has columns a and c₀+τc₁. Vanishing of A(a,c₀+τc₁) and B(a,c₀+τc₁) gives Ω(XP,FP)=0 entry by entry. The same XP,FP give positive definite T and Im T₀₁=τ. These computations use the physical columns directly. A Hessian interpolation and the production of the initial rank and independence data remain separate mathematical inputs to the wider application.

## Restriction and the right inputs

`restrictPhysicalLeftPair` multiplies a real column table by the ordered real coefficient matrix and composes this operation with the original real-linear map from the right space. Its complexification at b₁,b₂ agrees with first forming the complex table at b₁,b₂ and multiplying it by the same ordered real coefficient matrix. For each matrix entry the real and imaginary parts are the same two sums in the same order. Only the left column index being summed needs to be finite. This identity retains the specific right vectors and the two original left coefficient vectors in either evaluation order.

## Independent kernel audit

| Source | Definitions | Theorems | SHA-256 before and after verification |
| --- | ---: | ---: | --- |
| PhysicalCompatibilityChart | 4 | 3 | `c22c03a9ac76fe2953a767ad7412f9a510a86d4254a8e55a2cac3e18a110737f` |
| PhysicalCompatibilityForms | 4 | 5 | `e2915595adb92708df84f5e16aad3deb73f74a6c543d580d9d3b75e00b7c683b` |
| PhysicalLeftRestriction | 1 | 1 | `366e83975401405e15072f4390c8e129e1d82f1a8543681531b9e7a735fc3451` |
| PhysicalPlaneElection | 0 | 1 | `24a200194cea904813d541a4df7d249e27d5d9e9ed4862d4aee6c3a32bd61c18` |
| PhysicalElectionChecks | 0 | 1 | `54ca01fb80ff7e14fcc41aa3dd2cb26c980e3398f8f109bea87fa6fb37c98950` |

The five current file hashes match both sets of hashes in the verification record. The toolchain version command, explicit Lake target, default Lake build and fresh strict check each exited 0. Elapsed times were 0.065, 10.014, 1.879 and 2.730 seconds respectively. The strict run started at 18:26:07.533230 UTC on December 5, 2026, with warnings treated as errors. The report has SHA-256 `1a5b2e1a07f140d3d16ca79d10020fca6d2ac11ba74adfd2cb187b630a7bb1e5`. [Four-command verification record](logs/20261205T182217.500196Z-physical-election-prepublication/result.json)

The 20 printed signatures and 20 axiom reports each match the public declarations in the source files by full name, including the nested audit theorem. Each of the nine definitions and eleven theorems uses exactly `propext`, `Classical.choice` and `Quot.sound`. The number with an empty axiom set is zero. The five source files contain zero occurrences of `sorry`, `admit`, `sorryAx`, explicit `axiom` declarations or `unsafe`. The raw strict log has SHA-256 `933c04c6e8a1eb636c3bbc220bcdf9325e975c55ba86e44c6442b2c42ee86b6a`. [Signatures and transitive axiom reports](logs/20261205T182217.500196Z-physical-election-prepublication/strict-axioms.log)
