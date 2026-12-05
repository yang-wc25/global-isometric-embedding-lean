# Window 6 · proof obligations for the signed pencils

Phase 1, read at coordination baseline `349ac48fa159f454cdab696d10c332cbfcc2e09e`. All line numbers refer to `papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex` at `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`. The signatures below describe proposed local results. The final section distinguishes a checked scratch result from the remaining mathematics. Window 6 supplies finite signed ordinary patches to window 7; it supplies no embedded manifold on its own.

## The interface that must enter from earlier windows

At each mark of the **same** compact family `Z = M × [0,1] × Tᵖ` use `X = Tₓ*M`, `w = 2n−1`, `h = n−1`, `r = 96`, `p = ⌊n/20⌋`. The complete held table is onto with kernel `W ⊆ Sym²(X*)` of dimension `w`. `E` is a Euclidean bundle of rank `h`. `C : W → E` is the actual onto residual row compression with the prescribed energies, `K = ker C`, `dim K = n`. Each nonzero member of `Wℂ` has rank at least `⌊97n/100⌋`. For nonzero `u` and independent `u,v` in `Xℂ`, respectively, `dim Wᵤ ≤ n−1+J` and `dim(Wᵤ∩Wᵥ) ≤ J` for an absolute `J = O(√n)`. Each real nonzero member has at least `⌊n/8⌋` positive and negative indices. The terminal character covectors are differentials of characters of the *one* torus map. Their common span `P` has dimension between `p−1` and `p`, and any `p` labels span `P`. At a mark at most `O(√n)` of the `4n` masks vanish. Every set of `⌈31n/10⌉` active masked square readings spans `W*`. Each coefficient `Aᵢ : ℝ⁴ → E` has rank at least 3 on its positive fixed-energy sphere. Its value and angle derivative are readings on independent Riesz vectors in the actual energy coordinates. See 1481–1494, 1561, 1567–1575. The constants in the dimension tests precede the choice of `M,g`; analytic and metric floors later may depend on the installed data.

## Dependency order and contracts

P05 is a proposed local split of the tail of the draft P03, preserving the four reservations in the root DAG. These IDs name local proof obligations only. In the following contracts, `Gr(k,W)` is the Grassmannian, projective dimension bounds include the empty set, and a Schur derivative is taken on the actual pencil. Complex dimension bounds apply **after** complex directions and their witnesses have been projected. Real marking dimensions count smooth parameters.

| Local step | Lines | Inputs | Required conclusion |
|---|---|---|---|
| P01.01 | 1575, 1579 | above fibre data | Square pencil, Schur normal formula, independent `(δGᵢ,δG′ᵢ)` at one mark, and a finite slow rotation family submersive to `Gr(n,W)` at each mark. |
| P01.02 | 1588–1590 | one- and two-vector radical bounds | Bound the exceptional directions for `[ub]∈L`. Count corank strata, remove the identically zero matrix for any projective direction and bound the dimension of the radial-null locus. |
| P01.03 | 1592–1603 | P01.02, minimum rank, label span | At each fixed mark the multi-point frame count bounds the bad `K` parameters by the displayed codimensions for full and restricted Schur transversality. For each `K` outside those loci there is `A` such that outside `A` of dimension `≤n−d−2`, evaluation is onto, exact coranks are `<2⌈√n⌉`, both Schur maps are onto, and `u∉Rᵤ` whenever `Rᵤ≠0`. Some pencil value is invertible. |
| P01.04 | 1605–1615 | P01.03, erasure bound | At each fixed mark bound the extra bad-`K` locus. For `K` outside the listed bad loci and directions outside `A ∪ B`, with `dim B≤n−r²−2`, each exact-`r` point has a right pair with `rank [mⱼ u′ⱼ⊗vⱼ] = 2r²`. |
| P01.05 | 1617 | P01.01–04, smooth incidence strata and Sard | The first bad parameter image is measure zero in the common small ball, hence one arbitrarily small rotation works at **all** marks. The exceptional directions may be chosen separately in each elected fibre. |
| P02.01 | 1636–1673 | compact `RP²ᵐ⁻¹`, actual complexified tautological line | Stable triviality of `N λℂ` gives an equivariant unitary symbol on the antipodal sphere. |
| P02.02 | 1675–1708 | P02.01 | Hardy shifts on normalized monomials; compact commutators, Toeplitz product formula and an explicit two-sided parametrix modulo compacts for `T_U`. Fredholmness follows only after P02.03.a. |
| P02.03 | 1710–1784 | P02.02.c, P02.03.a as a child-level bridge, graded polynomial complex | Koszul operator has equivariant index 1; composition and the sign trace imply `2^(m−1) ∣ N`. |
| P02.04 | 1787–1837, 1865–1871 | arbitrary real linear pencil, assumption of everywhere corank `<c` for contradiction, closed subcomplexes from P02.06.a after P02.04.a | Spectral gap cover; rank-`j` bundles on each gap. On each subordinate compact subcomplex the exterior-power coefficients give an explicit integral determinant annihilating the restricted tautological class. |
| P02.05 | 1839–1863 | integers `1≤c≤n`, `0≤j<c` | The determinants are positive with the uniform bound `Dⱼ ≤ (j+1)! (3n)^((j+1)²)`. Independent arithmetic and linear algebra. |
| P02.06 | 1865–1905 | P02.04.c, P02.05.a–b, and subordinate cover P02.06.a | Tensor two-term complexes exact pointwise on the cover. Obtain `I z=0`, `I=2^(c−1)∏Dⱼ>0`, and `I<2^(m−1)`. |
| P02.07 | 1622–1634, 1899–1911 | P02.03, P02.06 | On **every** real `(d+1)`-plane, **every** linear `n×n` pencil attains corank `≥c` at a nonzero vector. This universal theorem has no P01 input. |
| P03.01 | 1916–1921 | P01.05, P02.07, inertia | For a nominated real unit stress and either sign, slice a definite `k=⌊n/9⌋` plane then a `d+1` plane. Obtain a real signed transverse exact-`r` sheet of dimension `k−1−r²` inside the first plane. |
| P03.02 | 1923 | P03.01, P01.04, rank/radical bounds, actual `C` | On that sheet choose `G=⌊n/(17r)⌋` groups with left `r`-planes in direct sum, one common family of `2G` independent physical weak readings, and a nonzero cubic minor in each group. |
| P04.01 | 1927–1941 | P03.02, held table, residual sphere variations | Compute the actual leading physical derivative; at fixed values prescribe both complete complex contraction arrays in each group simultaneously. |
| P04.02 | 1943–1950 | P04.01, P01.05, marked stress bundle | Elect one section with a successful group for every marked unit stress. At that group `rank S′≥9` and an evaluation of the three alternating forms has rank 3. Reinstate all first-election inequalities. |
| P04.03 | 1952–1957 | P04.02, Schur submersivity on the definite slice | Produce simple complex polarization roots on opened real ordinary doubles, a positive Gaussian completion and a varying positive eigenvalue ratio, for a nontrivial signed family of actual directions. |
| P05.01 | 1959–1961 | **P04.03**, real-analytic Schur submersion at original high node | On every smaller nonempty ambient ordinary patch through these openings, no nonzero real homogeneous quadratic vanishes identically. |
| P05.02 | 1963–1965 | P05.01, compact shrunken charts, finite smooth dependence of low jets | Nonzero determinant Hessian, finite directional derivative floors, broad sublevel estimate, and persistence at the same realized low jets. Together with P04.03 these feed 1971–1994 and 2380–2430. |

The linear obstruction P02.07 may be developed independently of the election. The signed application P03.01 needs both branches. The quadratic test P05.01 uses opened doubles from P04.03; exporting it inside an unsplit prerequisite `P03` of `P04` would create a cycle. Window 7 proves the comparison between the model and the normalized shape of the installed map. P04.01 gives its leading formula and finite continuity requirements. Physical realization is a downstream obligation, avoiding a dependence on a map still to be constructed.

## P01 · finite-dimensional elections

For a fixed `u` put `M(u)b(Q)=Q(u,b)` for `Q∈K`; `Rᵤ=ker M(u)` and the left nullspace is `Uᵤ=K∩Wᵤ`. Choose complementary bases so the pivot of `M(u)` is invertible and both off-diagonal blocks vanish at the point. For a nearby block matrix `[[A,B],[C,D]]`, subtract `C A⁻¹` times the top rows and eliminate `B` on the right. Rank equals `rank A + rank(D−CA⁻¹B)`. At the basepoint the derivative of the last block is `Qₐ(η,bₜ)`. Taking `η=u` gives zero. Rank-nullity for `C` gives square dimensions, not an identification of its two kernel spaces.

Write `A` for one coefficient matrix with its Hilbert–Schmidt pairing in energy coordinates, `T ⊂ ℝ⁴` the span of the two independent evaluation vectors, and `A⊥ = A ∘ proj(T⊥)`. Then `A⊥ ≠ 0` because `rank A≥3`. Choose `H` with the two prescribed vector readings by inverting the Gram matrix of the two inputs on `T`, and extend by zero on `T⊥`. Then `H − ⟨A,H⟩A⊥ / ‖A⊥‖²` has the desired readings and is tangent to the sphere. The active readings span `W*`, giving every `δC ∈ Hom(W,E)`. For a right inverse `s` of `C`, the derivative of the kernel graph is the class of `−s δC|K` in `Hom(K,W/K)`. Patching exponentially parametrized skew endomorphisms over finitely many slow trivializations supplies a common smooth family. Surjectivity at individual marks does not assert independent values across marks.

For `H=W*`, `[ub](Q)=Q(u,b)`, `Aᵤ=[uX]`, the derivative image on independent pairs is `Aᵤ+Aᵦ`, whose annihilator is `Wᵤ∩Wᵦ`. Its rank is at least `w−J`. The smooth-stratum inverse-image dimension of a fixed subspace `L≤H` is at most `2n−(w−J)+dim L`. On the parallel branch use `[u²]`, derivative `2[u·]`, rank `≥n−J`. Projecting both gives the stated loose `2J+dim L+2` upper bound. When `W → X*` is onto, the exact rank-`n−j` cost for a moving `n`-frame is `j²` by a Schur chart. The frame quotient has constant fibre dimension. A projective `u` with `K⊆Wᵤ` costs at least `n(n−J)−(n−1)` after allowing directions. If the radial-null locus has a component of dimension `t₀=n−1−d`, two generic score rows `[u²],[v²]` are independent by the fixed-`L` bound. Two rows in `Ann K` cost `2n`; allowing two directions and recovering dimension `2t₀` of the choices in the bad fibre leaves `2+2t₀`.

For a putative component of failed positive exact-corank `j<2S`, `S=⌈√n⌉`, use `L=2` for all of `X` and `L=64` for `P`. For generic `uᵢ` the `Fᵢ=[uᵢRᵢ]` are in direct sum by the fixed-`L` estimate applied with the other `F`'s fixed. The `Uᵢ` are in direct sum because the projective radical union for the earlier sum has dimension at most `n−⌊.97n⌋+2LS−2`. At an onto direction `Aᵤᵢ ∩ Ann K=Fᵢ`. Consequently the other `F`s restrict independently to `Wᵤᵢ`. Put `j*=Σjᵢ`, `X₀=(ΣFᵢ)⊥`. The choices of `Rᵢ`, `Uᵢ≤X₀∩Wᵤᵢ` and a completing `K≤X₀` have dimensions `Σjᵢ(n−jᵢ)`, `Σjᵢ(h−j*)` and `(n−j*)(h−j*)`. Their sum is `nh−Σjᵢ²`. For a Schur failure include a projective witness on each `jᵢ²` array. Some witness row `zₐ∈Rᵢ` is nonzero and independent of `uᵢ`. Its variation in `Qₐ` has kernel at most `J` before restriction, and restricting the target to a tested space of dimension `l′` loses at most `n−l′`. Thus it imposes at least `l′−1−(j*−jᵢ)−J` conditions. Including projective witness parameters `jᵢ²−1` and allowing `L(n−1)` directions with fibre dimension `≥Lt₀` leaves at least `L(l′−J−2LS−d)`. These charges exceed `n+1+p` on the absolute tail. If the pencil were singular everywhere, on the open stratum of least positive corank the Schur block would vanish identically, contradicting its surjective derivative there.

For exact `r` and `L=4`, choose the tested right pair by pivot. Freeze the `2r` independent linear readings of each group on `P`, independent by restricted Schur surjectivity. Each left frame row can still vary in `V₀=(X₀∩Wᵤ)∩{Q:Q(b₁,P)=Q(b₂,P)=0}`, of dimension at least `h−3r−2p`. A nonzero `r×2r` projective witness `Λ` has `Λvⱼ≠0` except on at most `p−1` labels, since the readings `P→ℂ²ʳ` are onto and every `p` terminal labels span `P`. Enough active labels remain to span `V₀*` by restriction. Choose `dim V₀` independent square scores and vary each row on that basis. The equations `(Λvⱼ)⋅u′ⱼ=0` are independent over these labels because arbitrarily prescribed tuples of row-scores are attainable. The four-node extra cost is at least `4(h−3r−2p−2r²+1)`, in addition to `4r²` cancelled by the direction fibre recovery. Define `B` from the complex *all-pairs* failure and take the fibre closure. No irreducibility hypothesis is used.

A tilted smooth map of a material patch into a parameter stratum need not be transverse. For the transfer in line 1617, stratify the incidence and its projection *to base data* by smooth constant-rank pieces. On each piece use at most `nh−e` extra parameters beyond base data, extend parametrizations locally across the base piece by a retraction, then pull them back to the actual marks. The submersive coefficient parameter adds its ordinary fibre dimension. After adding the marking dimension the parameter bad set is covered by countably many images of smooth maps from smaller-dimensional domains. Sard then supplies the single rotation. The complex fibre dimensions, constructible all-pairs projection, smooth real stratifications, compact patches, and Sard instance are separate formal obligations.

## P02 · obstruction on an arbitrary real test plane

Fix `1≤c≤n`, `d=⌈8c³log₂(3n)+8c²log₂(c+1)⌉+20`, `m=⌊(d+1)/2⌋`. An element of `Hom(P,End(ℝⁿ))` restricted to a test plane induces a bundle map `nλ→1ⁿ` by `v⊗u↦A(u)v` over `RPᵈ`. The missing reusable implication at P02.01–03 is a topological statement about the **complexification of the real** tautological line over `RP²ᵐ⁻¹`. A determinant argument alone detects only parity. A finite-dimensional Euler characteristic alone does not supply this torsion bound.

* **Tautological obstruction.** Write `z=[λℂ]−1`. If `Nz=0`, group completion gives an auxiliary summand for a bundle isomorphism. On compact projective space it embeds isometrically in a finite trivial bundle using a finite partition of unity; add its orthogonal complement. Pull back and polar-decompose the stabilized isomorphism over the sphere to get a unitary symbol intertwining `V=εᴺ⊕1ˢ` and `W=1ᴺ⁺ˢ`. On the Hardy closure of holomorphic polynomials the weighted shifts have weights `√((αⱼ+1)/(|α|+m))`. Gaussian integration gives the monomial normalization. Each commutator of a shift with an adjoint has tail norm `O((1+k)⁻¹)` beyond degree `k` and a finite-rank truncation. Ordered monomials give the Toeplitz product formula modulo compacts, and uniform polynomial approximation extends it to continuous matrix symbols. Hence `T_U` has an equivariant Fredholm index. On the exterior algebra of `εᵐ`, the Koszul operator `D=δ+δ*` has `D²=1` modulo compacts. The polynomial contraction `δs+sδ=k+q` in positive holomorphic plus exterior degree implies zero harmonic kernel there, including in the completion by projection onto the finite graded components. Degree zero contributes one invariant even vector. Swapping `D⁺` past `T_U` changes the composition by a compact. Equivariant index additivity and compact invariance give `V−W=(1−ε)^m ind_G(T_U)`. The trace at the involution gives `−2N=2^m t`, `t∈ℤ`, hence `2^(m−1) ∣ N`. Each analytic and equivariant step requires a checked model or a proved equivalent theorem. The restricted-complex-line torsion cannot be imported as a new assumption of the pencil theorem.
* **Gap coefficient.** Under the contradiction assumption take the full-rank open and, for `1≤j<c`, `σⱼ<σⱼ₊₁`. They cover projective space. On each gap, real self-adjoint spectral projections onto the lowest `j` singular modes on source and target have rank `j` and vary continuously. `A` identifies the orthogonal complements. Take the subordinate closed subcomplexes from P02.06.a *immediately after obtaining the open cover*. On the compact pieces `Yⱼ`, after complexifying the restricted small bundles, exterior generating functions satisfy `λₜ(Cⱼ)=λₜ(Kⱼ)((1+t)/(1+ℓt))ⁿ`, `ℓ=[λℂ]`, `ℓ²=1`. In `ℤ[L]/(L²−1)` evaluation at `±1` is injective: `a±b=0` implies `a=b=0`. The values of each positive-degree coefficient at `1,−1` are `0,2aₛ`, with `aₛ=Σᵤ 2^(u−1) choose(n,u) choose(s−1,u−1)` for `1≤u≤s`. Compare degrees `j+1,…,2j+1`, where the left side vanishes. Multiplying the resulting matrix by its adjugate yields `Dⱼ z=0` on `Yⱼ` from its column for `Λ⁰ Kⱼ=1`, where `Dⱼ=det(a_{j+1+i−q})` for `0≤i,q≤j`.
* **Positive, controlled integer.** The minor with rows `j+1,…,2j+1` and columns `0,…,j` of `(I+S)ⁿ(I−S)⁻ⁿ`, `S` the size `2j+2` subdiagonal shift, is `2^(j+1)Dⱼ`. All minors of `I+S` are 0 or 1 because nonzero matchings are order-preserving. For `(I−S)⁻¹`, subtract the next selected original column from each selected column except the last. The ordered columns now have pairwise disjoint supports in successive intervals, also giving determinant 0 or 1. In iterated Cauchy–Binet, advance the consecutive index set by one at `j+1` selected `I+S` factors, staying put at all others; all those minors equal 1. This uses `j+1≤n`, and proves strict positivity. For the coefficient `cₛ=[tˢ]((1+t)/(1−t))ⁿ`, `(1−t²)f′=2nf` gives `s cₛ=2n cₛ₋₁+(s−2)cₛ₋₂` for `s≥2`. With `c₀=1,c₁=2n` this proves `cₛ≤(3n)ˢ` inductively: after division by `(3n)ˢ` the numerator bound is `2/3+(s−2)/(9n²)≤s`. In a determinant summand the subscripts total `(j+1)²`. Thus `1≤Dⱼ≤(j+1)!(3n)^((j+1)²)`.
* **Global annihilator.** Subdivide to get a finite cover by closed subcomplexes `Yⱼ⊂Uⱼ`, allowing empties. On each, `Dⱼz=0` gives a stabilized isomorphism. Extend it as a bundle map everywhere by extending components after embedding the Hom bundle as a summand of a finite trivial bundle. The graded tensor product of all resulting two-term complexes is fibrewise contractible since at each point one factor is invertible. Exactness gives locally constant ranks of successive images by induction and yields the alternating K-class zero. Its alternating sum is `∏Dⱼ zᶜ`. Since `(ℓ−1)²=−2(ℓ−1)`, `I=2^(c−1)∏Dⱼ` annihilates `z` on `RPᵈ`. Restriction to `RP²ᵐ⁻¹` gives `2^(m−1)∣I`. Let `a=c³log₂(3n)` and `b=c²log₂(c+1)`. Using `Σₛs²≤c³` and `Σₛlog₂(s!)≤b` gives `log₂ I≤c−1+a+b≤a+2b`, whereas `m−1≥(d−2)/2≥4(a+b)+9`. Thus `0<I<2^(m−1)`, the contradiction. At fixed `c=96` the dimension parameter is `O(log n)` with an absolute constant.

## P03–P05 · signed sheets, a physical Gaussian, and the quadratic test

**Slicing and weak independence.** Real definite `k`-planes form a nonempty open by inertia. For fixed `dim Z=s` in projective `(n−1)`-space the incidence of points in `Z` and `k`-planes through them has dimension `s+(k−1)(n−k)`; subtracting the Grassmannian dimension `k(n−k)` leaves `s+k−n`. Apply this fibre dimension bound to `A,B` and the incidence transversality calculation separately to each good rank stratum. The generic complex open intersects the real definite open by density in a real Grassmann chart. Inside the selected `D`, generic real `d+1` planes miss `A` and are transverse. P02 supplies a possibly *higher* corank `j≥r`; the submersion gives small Schur values of rank `j−r`, producing exact-`r` real points with the original sign. The sheet in `PD` has dimension `k−1−r²`, exceeding `dim(B∩PD)`.

For prior weak span `S₀≤E*` of dimension `t`, set `W′=C⁻¹(S₀ᵒ)` and `N(u)={b:∀Q∈W′,Q(u,b)=0}`. By onto `C`, for each `b∈Rᵤ` the functional `[ub]` factors uniquely through `C`. Call it `λ(b)`. The identity `λ(b)∈S₀ ↔ b∈N(u)` follows from finite-dimensional double annihilation and surjectivity. On a constant-rank stratum of `dim N(u)≥2` choose a local differentiable section through a `b` independent of `u`. Differentiate `Q(u,b)=0` with `Q∈W′ᵤ` held fixed: `Q(η,b)=0`. Since `dim W′ᵤ≥n−1−t` and the kernel of its evaluation at `b` is at most `J`, the affine tangent dimension is `≤1+t+J`; projectivizing removes the radial direction. At a point outside this locus at most one weak reading is lost modulo the previous span. Avoid also the previous left radical union of dimension `≤n−⌊.97n⌋+H₀−2`, `H₀≤rG`. The discrete cubic minor as a polynomial in pair coordinates has real coefficients. A nonzero real polynomial cannot vanish on the nonempty open of pairs having independent weak readings modulo `S₀`. Iterating yields all groups. Positive normal Gram normalization changes the pair by an invertible real matrix.

**Physical derivative.** Complete shape `B̂` must be onto with kernel `K`, hence its transpose is an isomorphism from the actual normal coefficient space to `Ann K` in the fixed fibre pairing. For `b∈Rξ`, define `e_b` by `B̂ᵗe_b=ξ⊙b`. For a moving `Q` in the actual kernel, differentiating `B̂Q=0` with `ξ,b` fixed gives `f_Q(k)=−(DₖQ)(ξ,b)=⟨e_b,(DₖB̂)Q⟩`. Changing the extension of `Q` contributes zero on `ξ,b` at the mark. The fast derivative includes both held masters and `Σⱼmⱼ λ(b)(G′ⱼ)Q(βⱼ,βⱼ)βⱼ(k)` in native coordinates. The held term is fixed under coefficient derivative variations fixing all `Gⱼ`; the terminal characters in the two contractions and in `D_fast` must coincide. Under `x=φ(y)` the Hessian transforms as `(dφ)ᵗ H dφ+ξ D²φ`. `Im H` stays positive; the extra real term is also present in the transformed physical `f`.

For each group let `Rⱼ` be an unmasked `2r²`-column. `Pᵢ=Σmⱼ²RⱼRⱼᵗ` is positive definite by the active cubic span. For prescribed output `Y` set `sⱼ=mⱼRⱼᵗPᵢ⁻¹Y`, so `ΣmⱼRⱼsⱼ=Y`. Do this for each of the two weak components and every group; at each label solve all its `2G` scalar readings by `Λᵗ(ΛΛᵗ)⁻¹`. The fixed-value sphere tangent lift gives one actual perturbation per label including zero masks. Complex bilinearity converts the two real inputs `Q_c b₁,Q_c b₂` with complex outputs to the arrays `f_a(X_c), f_a(conj X_c)` invertibly. Their alternating skew parts and the full Hermitian part can now vary freely: the antisymmetrization map onto complex alternating matrices is split by halving, and the anti-Hermitian part of an arbitrary complex matrix gives an arbitrary Hermitian matrix after division by `i`.

**Codimension and opening.** If evaluation of three alternating forms never has rank 3, take a vector of maximal rank. At rank 2, choose a basis of the triple with `C₃a₀=0` and `C₁a₀,C₂a₀` independent. In the identically vanishing threefold wedge at `a₀+tv`, its linear coefficient puts all `C₃v` in their span. At rank 1 the same twofold wedge with a second form vanishing at `a₀` puts its image in a line; rank 0 is immediate. Hence some *coefficient combination with nonzero coefficients as a vector* has operator rank `≤2` (the resulting form can be zero). Rank-`≤8` symmetric failure has codimension `(r−8)(r−7)/2`; rank-`≤2` alternating failure has codimension `(r−2)(r−3)/2` before allowing the projective 2-dimensional space of combinations. Count by choosing a kernel plane and a nonsingular form on its quotient for each rank stratum. At `r=96` the charges are `3916` and `4369`. The product bad locus across all groups costs at least `3916G > 2n+p`. The marked unit stress costs `n−1` additional parameters. Submersivity, finite patch continuation and Sard permit re-electing the same coefficients while avoiding the first and second bad sets together.

After complex conjugation of `b` if needed, `S′` has positive index at least 5 (rank at least 9). The nonvanishing row minor is polynomial dense in the open positive cone. Pick `a` there with 3 independent evaluations. On a maximal positive subspace through `a`, the four functionals `A(a,·), B′(a,·), J′(a,·), S′(a,·)` have a common nonzero kernel vector `c₀`, independent of `a` since `S′(a,a)>0`. Choose `c₁∈ker A(a,·)∩ker B′(a,·)` with `J′(a,c₁)≠0`. On the plane `a,c₀+t c₁`, `Ω=0`, `T` stays positive, and `Im T₁₂=tJ′(a,c₁)` has nonzero derivative at zero. For small `t≠0` the compatibility quadratic evaluated at `b` is zero and its projective derivative in the independent direction `conj b` is `−4 Im T₁₂≠0`. Work on a smaller interval **away from zero** to continue the simple root through opening with uniform margins and nonzero ratio derivative. Prescribe a rank-`r−2` Schur block with the desired left/right two-planes as kernels, multiply by a small positive opening, and lift using the Schur submersion on `D`.

An isotropic plane with positive Hermitian pairing and its conjugate span a nondegenerate real symplectic subspace after descent. Choose Darboux pairs in its real symplectic complement and add a positive complex line in each pair. The positive Lagrangian has zero intersection with pure covectors and hence is a graph `H`; it is symmetric with positive imaginary part. Put `u,v` for the columns of `(Im H)¹ᐟ²[X₁ X₂]`, `T` their Gram. Compress `2i(uv*−vu*)` to their span. In column coordinates its matrix is `2i [[0,1],[-1,0]]T`. Its trace is `4 Im T₁₂`, its determinant is `−4 det T<0`. Therefore the two nonzero eigenvalues have opposite signs and their ratio `R=λ₊/|λ₋|` satisfies `√R−1/√R=2 Im T₁₂/√det T`. The scalar function of `R>0` on the left has positive derivative. This proves transversality on the selected interval (and provides endpoints bracketing an interior positive quadratic irrational).

**Ambient quadratic test.** At fixed material mark the high-node Schur block is rational and analytic on its pivot domain. The analytic submersion theorem supplies coordinates `(Z,y)` near that node. In a Frobenius ball about zero the real rank-`r−2` matrices are connected: use singular-value decomposition, the connected real Stiefel manifolds of `r−2` frames in `ℝʳ`, and the connected positive ordered singular values inside the ball. The closure includes every matrix of lower rank in the ball by adding arbitrarily small singular values in its orthogonal complements. The product with the free ball is connected. The four ordinary equations leave all remaining ambient directions free, giving dimension `n−5`. A quadratic vanishing on an open piece of the opened host therefore vanishes by real analytic continuation across the connected ordinary stratum and by continuity on its lower-rank closure. In the original affine chart a nonzero homogeneous quadratic dehomogenizes to a nonzero polynomial of degree at most two. Its lowest nonzero term has degree 0, 1 or 2, preserved by an invertible analytic coordinate derivative at the origin. Testing `(tZ,ty)` as `t→0` makes that homogeneous term zero on `rank Z≤r−2` times all free coordinates. Every sum of at most two elementary position vectors has rank at most 2; the free coordinates have no rank cost. Coordinate axes determine constants and linear terms. For a real symmetric bilinear form use `2B(eᵢ,eⱼ)=q(eᵢ+eⱼ)−q(eᵢ)−q(eⱼ)`; all those tests are in the cone since `r≥4`. This forces every coefficient to vanish, a contradiction. The Hessian of `det M` at an ordinary point has nonzero quadratic part: the invertible complementary minor times `det` of the onto linear `2×2` Schur block has some nonzero value.

On compact strictly interior charts the unit quadratics and smooth parameter families admit a finite cover by directional derivative witnesses, with a positive lower floor by shrinking the boxes. First use nonvanishing of each analytic germ in its *angular* variables, then polarization at its first nonzero homogeneous order. On a one-dimensional section of sublevel measure `L`, select `a+1` points separated by `L/(2a+2)` by alternating quantile intervals. The divided-difference upper bound is `C_a t L^(−a)`, while the mean-value lower bound is `c/a!` for `|∂ₑᵃ q|≥c`. Hence sectional measure `≤C t^(1/a)`. Integrate transverse coordinates; zeroth-order witnesses have empty small sublevels. Multiplication by a smooth positive factor preserves vanishing order. The finite Schur, root and Gaussian equations depend smoothly on the frozen physical low jet, so angular differentiation to these finitely many orders introduces no higher material derivative. Windows 7 and 8 must verify this for one actually installed graph.

## P02 child obligations and Lean target shapes

Each parent gathers its own terminal children, with the edges shown here. The compact-only `K⁰` route orders P02.04.a → P02.06.a → P02.04.b → P02.04.c → P02.06.b. P02.06.a consumes only P02.04.a. P02.02.c yields a compact parametrix; the independent Hilbert-space theorem P02.03.a is needed to infer Fredholmness. A lemma about quasi-inverses with finite-rank errors alone does not discharge this use of a compact-error parametrix. A child may consume a *different*, already earlier parent. No child consumes its own parent. Schematic `K0`, `UnitarySymbol`, `Fredholm`, `indexG`, Hardy and spectral-bundle operations below denote the mathematical objects in the proofs above. They need constructions and instances at the actual pin; naming them in this table does not provide those constructions. The propositions after the arrow are the required outputs.

| Leaf | Lines | Parents | Target shape (mathematical Lean notation) |
|---|---|---|---|
| P02.01.a | 1651–1657 | compact projective model, actual `K0` equality | `0<N → N • z = 0 → ∃ s, BundleIso ((N • λℂ) ⊕ 1^s) (1^(N+s))`. Embed the auxiliary stabilizing bundle by a finite partition of unity. |
| P02.01.b | 1658–1673 | P02.01.a | `stableIso → ∃ U : C(Sphere(2*m−1), U(N+s)), ∀ z, U(−z) * τV = τW * U(z)`. Pull back the sign action and take fibrewise polar. |
| P02.02.a | 1675–1689 | normalized sphere measure | `⟪mon α,mon β⟫ = if α=β then α!*(m−1)!/(\|α\|+m−1)! else 0`. Compare Cartesian and radial Gaussian integrals, using `m≥1`. |
| P02.02.b | 1686–1697 | P02.02.a | `S j eα = weight j α • e(α+eⱼ)` and `IsCompactOperator (adjoint (S j) ∘ S l − S l ∘ adjoint (S j))`. Treat the finitely many degree-zero exceptions before truncating. |
| P02.02.c | 1697–1708 | P02.01.b, P02.02.b | `∀ f g continuous, IsCompactOperator (T f ∘ T g − T(f*g))`; specialize to `U,U*` in both orders to obtain equivariant two-sided inverse modulo compact errors. Needed for matrices between two representation fibres. |
| P02.03.a | 1710–1738 | ordinary Hilbert-space Fredholm model (independent of all Toeplitz and Koszul operators) | `inverseModCompact T ↔ Fredholm T`, compact perturbation invariance and `index(S∘T)=index S+index T`; prove the Atkinson compact-error-to-Fredholm implication for closed range and finite kernel/cokernel directly, then give the corresponding restrictions to the ±1 subspaces and tensor compatibility in `R(C₂)`. |
| P02.03.b | 1740–1751 | P02.02.b, P02.03.a | For the Koszul `δ`, prove `δ²=0`, equivariance of `D=δ+δ*`, and `D²−1` compact; conclude `Fredholm D⁺`. |
| P02.03.c | 1753–1765 | P02.03.b | Prove `δs+sδ=(k+q)I` on each finite homogeneous piece. Project harmonic vectors to these pieces; deduce `indexG D⁺ = 1` including parity and action on constants. |
| P02.03.d | 1767–1784 | P02.01.b, P02.02.c, P02.03.a, P02.03.c | Apply the compact-parametrix bridge to `T_U` to obtain its equivariant Fredholm index, then compare swapped compositions modulo compacts and take the sign trace. Target `∀ m N : ℕ, 1≤m → 0<N → N • z_RP(2*m−1)=0 → 2^(m−1) ∣ N`. |
| P02.04.a | 1791–1807 | general real test-plane pencil and contradiction hypothesis | `∀ x, corank(A x)<c` on projective lines implies a finite open gap cover with actual rank-`j` complex bundles `Kⱼ,Cⱼ` and an isomorphism of the complementary bundles. |
| P02.04.b | 1809–1825, 1865–1871 | P02.04.a, P02.06.a, exterior powers | Restrict the gap bundles and complement isomorphism to compact `Yⱼ` first. Multiplicativity gives the lambda-series equality in `K⁰(Yⱼ)[[t]]`. For `s≥1`, `coeff s (((1+t)/(1+ℓ*t))^n) = −aₛ*(ℓ−1)` in the universal rank-two ring before specialization. |
| P02.04.c | 1827–1837 | P02.04.b | Using degrees `j+1,…,2j+1`, prove `Dⱼ • restrict z Yⱼ = 0` by the adjugate and `Λ⁰Kⱼ=1`. Include the full-rank `j=0` gap, for which `D₀=n`. |
| P02.05.a | 1839–1854 | explicit integer `aₛ`, `j+1≤n` | `0 < D n j` by totally nonnegative bidiagonal and cumulative-sum factors, iterated Cauchy–Binet and an explicit unit-weight chain. |
| P02.05.b | 1856–1863 | explicit integer `aₛ`, `1≤n` | Establish the coefficient recurrence, induction bound, then `D n j ≤ ((j+1)!:ℤ)*(3*n)^((j+1)^2)` by determinant expansion. |
| P02.06.a | 1865–1871 | P02.04.a, triangulation of finite real projective space | Obtain closed subcomplexes `Y j ⊆ gap j` whose union is all of `RPᵈ`, with a common subdivision subordinate to the opens. |
| P02.06.b | 1873–1899 | P02.04.c, P02.05.a, P02.06.a | Extend stabilized isomorphisms from the individual `Yⱼ` as global maps; tensor their complexes. Show fibrewise exactness, local constant image ranks and `I • z_RP(d) = 0`. |
| P02.06.c | 1897–1905 | P02.05.a, P02.05.b | For the stated `d` and `m=(d+1)/2` with natural division, prove `0<I ∧ I<2^(m−1)` using the floor, factorial and sum-of-squares bounds. |
| P02.07.a | 1899–1911 | P02.03.d, P02.06.b, P02.06.c | Restrict to the linear `RP²ᵐ⁻¹`; divisibility contradicts strict smallness. Instantiate every plane by restricting the arbitrary pencil to the subspace. |

## Local signatures at the frozen geometric model boundary

`V n` abbreviates `Fin n → ℝ`; `K_u`, `R_u` and the weak lift have the formulas above. The following tier uses existing Mathlib types and shows the intended binding of actual maps. Status is source-level candidate except for the subsequent standalone Std block.

```lean
-- Ambient variable declarations with the usual finite-dimensional module instances.
-- F is ℝ or ℂ. K is included in the space of symmetric bilinear forms by `forms`.
variable {F X E W K : Type*} [Field F]
variable [AddCommGroup X] [Module F X] [FiniteDimensional F X]
variable [AddCommGroup E] [Module F E] [FiniteDimensional F E]
variable [AddCommGroup W] [Module F W] [FiniteDimensional F W]
variable [AddCommGroup K] [Module F K] [FiniteDimensional F K]

-- P01.01. Type of `evaluationPencil_exists`:
-- ∀ forms : K →ₗ[F] X →ₗ[F] X →ₗ[F] F,
--   ∃ M : X →ₗ[F] X →ₗ[F] Module.Dual F K,
--     ∀ (u b : X) (Q : K), M u b Q = forms Q u b

-- P01.01. Square-dimension statement over a field.
-- Type of `residualKernel_finrank`:
-- ∀ (n : ℕ) (C : W →ₗ[F] E), 1 ≤ n → Function.Surjective C →
--   Module.finrank F W = 2*n-1 → Module.finrank F E = n-1 →
--   Module.finrank F (LinearMap.ker C) = n

-- P03.02. Type of `weakReading_existsUnique`:
-- ∀ (C : W →ₗ[F] E) (φ : Module.Dual F W), Function.Surjective C →
--   (LinearMap.ker C ≤ LinearMap.ker φ) →
--   ∃! λ : Module.Dual F E, λ.comp C = φ

-- P02.07. Here D is the quantified test plane and d is the specific function
-- d(c,n) = ceil(8*c^3*log₂(3*n)+8*c^2*log₂(c+1))+20 as defined above.
-- Type of `realPencil_highCorank` (P a real vector space):
-- ∀ (c n : ℕ), 1 ≤ c → c ≤ n → ∀ (D : Submodule ℝ P) [FiniteDimensional ℝ D],
--   Module.finrank ℝ D = d c n + 1 →
--   ∀ A : P →ₗ[ℝ] ((Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)),
--     ∃ u : D, u ≠ 0 ∧ c ≤ Module.finrank ℝ (LinearMap.ker (A (u : P)))

-- P05.01. V here abbreviates Matrix (Fin r) (Fin r) ℝ × (Fin s → ℝ).
-- Type of `bilinear_zero_of_rankTwo_cone`:
-- ∀ B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ,
--   (∀ x y, B x y = B y x) →
--   (∀ (Z : Matrix (Fin r) (Fin r) ℝ) (y : Fin s → ℝ),
--      Z.rank ≤ 2 → B (Z,y) (Z,y) = 0) → B = 0
```

The final cone lemma is valid for every `r`; `r≥4` enters only in the application `2≤r−2`. For the weak-reading theorem, construct the descent on `W/ker C` with `Submodule.liftQ`, compose with the inverse of the quotient isomorphism to `E`, and use surjectivity for uniqueness. For the square dimension, rewrite the range of `C` as `⊤` in `LinearMap.finrank_range_add_finrank_ker`. For the pencil proper, build the iterated linear map by permuting the three variables of `forms` and prove its evaluation formula by reduction. Impose symmetry of the included forms in their `X` inputs when identifying the projective radial derivative and two-sided kernel computations.

The high-level signatures below are type *schemas*: their fibre predicates are expanded in the numerical contract table and in the constructions above. The strings `GenericK`, `SameFamily`, `K0`, `OrdinaryPatch` or `FiniteFloors` may not enter a final theorem as unchecked instances. `GenericK` means the complement of the projected exceptional parameter loci of the stated codimensions; `SameFamily(ρ)` uses exactly the initial slow coefficient section acted on by a common finite vector of rotations `ρ`.

| Node | Remaining signature at the geometric interface |
|---|---|
| P01.01 | `∀ z, ∀ δg δg′ : (Fin (4*n) → E z), ∃ δρ, ∀ i, valueDeriv z i δρ = δg i ∧ angleValueDeriv z i δρ = δg′ i`; the full tangent-to-`Gr` surjection follows as above. |
| P01.02 | `∀ L ≤ Wℂ*, projDim { [u] \| ∃ b≠0, [ub]∈L } ≤ 2*J+dim L+2`; on the surjective locus `codim {K \| corank M_K(u)=j}=j²` whenever that stratum is nonempty, and the two-point charge applies to large radial-null fibres. |
| P01.03 | `GenericK K → ∃ A, algClosed A ∧ dim A≤n−d−2 ∧ ∀ [u] ∉ A, onto(eval W u) ∧ corank(M_K u)<2*S ∧ (Rᵤ≠0 → u∉Rᵤ) ∧ onto(dSchur X u) ∧ onto(dSchur P u)` plus existence of an invertible value and `M_K(u)≠0` for `u≠0`. |
| P01.04 | `GenericK K → ∃ B, algClosed B ∧ dim B≤n−r²−2 ∧ ∀ [u] ∉ A∪B, corank(M_K u)=r → ∃ b₁ b₂∈Rᵤ, independent b₁ b₂ ∧ rank(maskedCubicCols u b₁ b₂)=2*r²`. |
| P01.05 | `∀ V ∈ 𝓝 0, ∃ ρ∈V, ∀ z, (P01.03 and P01.04 conclusions hold for K=(C_{ρ,z}).ker)`, maintaining the original energy spheres, minimum ranks and surjectivity. |
| P03.01 | `∀ z τ ε, τ∈unit(K_z) → ε∈{−1,1} → ∃ D S, dim D=k ∧ S≠∅ ∧ S⊆PD ∧ smoothDim S=k−1−r² ∧ ∀[u]∈S, ε*τ(u,u)>0 ∧ corank M(u)=r ∧ onto(dSchur D u)` on an exact-`r` high-node sheet outside `A`. |
| P03.02 | `∀ z τ ε, ∃ nodes : Fin G → signedSheet z τ ε, ∃ pairs : ∀ i, Fin 2 → R_(nodes i), directSum Uᵢ ∧ LinearIndependent ℝ (flatten λ_i(pairs i)) ∧ ∀ i, cubicRank i = 2*r²`, for the nominated unit stress and sign above. |
| P04.01 | `∀ Y Y′ : Fin G → Matrix (Fin r) (Fin r) ℂ, ∃ δρ, (∀ j, δGⱼ=0) ∧ (∀ i a c, δfᵢₐ(Xᵢ_c)=Y i a c ∧ δfᵢₐ(conj Xᵢ_c)=Y′ i a c)` for actual `f` and groups at the mark. |
| P04.02 | `∀ V∈𝓝 0, ∃ ρ∈V, (P01.05 all-mark conditions) ∧ ∀ z τ ε, ∃ group, rank S′≥9 ∧ ∃ a, independent (A(a,·),B′(a,·),J′(a,·))` with all quantities from `SameFamily(ρ)`. |
| P04.03 | At every marked unit stress/sign of the elected family, `∃` ordinary signed angular open and curve of true nodes with Schur corank 2, simple nonreal right root, positive physical pair Gram, positive symmetric Gaussian `H` satisfying `H Xₐ=fₐ`, and a ratio whose derivative is bounded away from zero on a closed subinterval with bracketed positive quadratic irrational. |
| P05.01 | For the full `(n−5)`-dimensional ambient ordinary open through an elected opening, `∀ q ≠ 0 homogeneousQuadratic, ∀ U nonempty relativelyOpen, ∃ ξ∈U, q(ξ)≠0`; the argument uses the same high-node chart in `(Z,y)`. |
| P05.02 | On smaller compact patches `∃ N : ℕ, ∃ c C γ > 0`, jointly for all unit quadratics and all sufficiently close normalized low data, finite directional witnesses of orders `≤N` have floor `c`, and `volume {ξ∈box \| \|q(ξ)\|≤t} ≤ C*t^γ` for small positive `t`. Ratio endpoints and positivity remain strict on those same shrunken neighborhoods. |

## Numerical handoff for the absolute tail

The following sufficient inequalities use signed integer or real differences, avoiding truncated subtraction. Set `S=⌈√n⌉`, `p=⌊n/20⌋`, `h=n−1`, `k=⌊n/9⌋`, `t₀=n−1−d`, `tᵣ=n−1−r²`, `M=n+1+p`, `G=⌊n/(17r)⌋`. Let the upstream absolute integer bounds be `J(n)≤C_J S` and `V(n)≤C_V S` for the number of vanished masks. Each row is a sufficient paper-level test for window 6; a threshold that satisfies one row can still fail the others.

| Lines | Sufficient eventual conditions | Growth with all upstream constants fixed |
|---|---|---|
| 1588–1590 | `2J+2<t₀`, `2J+3<t₀`, `(2S)²−(n−1)>M`; `n(n−J)−(n−1)>M`; `2+2t₀>M`. | `t₀/n→1`; large corank pays at least `3n+1` after directions, and `2t₀/n→2`. |
| 1592–1603, 1610 | For `L=2,64` with `t=t₀`, and `L=4` with `t=tᵣ`, use `2J+2LS+2<t` and `n−⌊97n/100⌋+2LS−2<t`. Ensure `h>2LS` for nonnegative frame budgets, and `r<2S`. | Fixed multiples of `√n` are sublinear; the radical term has leading fraction `3/100`. |
| 1599–1603 | `2(n−J−4S−d)>M` and `64((p−1)−J−128S−d)>M`. | The left leading coefficients are `2` and `64/20`; the right is `1+1/20`. |
| 1605–1617 | `4n−V−(p−1)≥⌈31n/10⌉`, `4(h−3r−2p−2r²+1)>M`; `2r≤p−1`. | The surviving labels have asymptotic fraction `4−1/20`. The four-point charge has leading coefficient `4(1−2/20)`. |
| 1622–1911 | `1≤r≤n`, `d+1≤k` and, for possible exact-`r` transverse charts, `r²≤d`. The last follows directly from the formula for `r=96`. | `d=O(log n)`; an explicit independent bound for this one plane budget follows below. |
| 1916–1923 | `k≤⌊n/8⌋`, `k−1−r²>n−⌊97n/100⌋+rG−2`, `k−1−r²>2G+J`, `r−1≥2`. | `1/9 > 3/100+1/17` and `1/9>2/(17r)`. |
| 1941–1950 | `2G≤h` and `3916 G>2n+p`. | `3916/(17·96)>2+1/20`; `n≥12000` suffices for this last product inequality by the Std check. |
| 1952–1965 | `r≥9`, `r−2≥2`, and the open real sheet and compact windows supplied by earlier nodes. | Dimension budgets stop here. Finite angular orders, floors and chart counts are chosen after `n,M,g`. |

For the explicit P02 plane budget alone, `8·96³=7,077,888=:a`, `8·96²·log₂97 < 8·96²·7=516,096`. Given `n≥2³²`, take `k′=⌊log₂ n⌋≥32`. Since `2^k′≤n<2^(k′+1)`, `log₂(3n)<k′+3`. The argument of the ceiling is **strictly less** than the integer `a(k′+3)+516,096`. Its ceiling is at most that integer, so `d+1≤a(k′+3)+516,117`. The looser bound with `516,118` also suffices. At `k′=32` nine times the looser right side equals `2,234,179,782≤4,294,967,296`. If it is paid at `k′`, the next affine budget at most doubles, while the available power of 2 doubles. Thus `9(d+1)≤2^k′≤n` for all `n≥2³²`. The integer induction appears in the checked block below; the logarithm/ceiling comparison is a mathematical derivation. `2³²` is **only** a sufficient bound for the plane-size test.

## Validation and the first unresolved implication

For P01.01 the first unclosed integration implication is to derive the markwise sphere tangent and Grassmannian submersion for the *one* eligible output family from windows 3–5. The fixed-mark argument is above; a checked family and checked patched rotations are still needed. For P02 the first topological branch requires the model identifying the actual stabilized complexified tautological bundle and its equivariant unitary symbol, followed by the Hardy/Fredholm chain. No contradiction in the paper's pencil inference was identified in this review. The first missing formal implication is distinct from a mathematical counterexample. None of these missing implications should be assumed as a field of an input used to assert the final embedding.

Source-local Mathlib anchors at `56a005855ea17e0b0958f73ec801ae140b0a1679` include `LinearMap.finrank_range_add_finrank_ker` in `Mathlib/LinearAlgebra/FiniteDimensional/Lemmas.lean`, `Submodule.liftQ` in `Mathlib/LinearAlgebra/Quotient/Basic.lean`, `Matrix.det_fromBlocks₁₁` in `Mathlib/LinearAlgebra/Matrix/SchurComplement.lean` (requires an invertible top left block), and `AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero` in `Mathlib/Analysis/Analytic/Uniqueness.lean` (a chart-level analytic identity theorem; passage between connected analytic manifold charts still needs proof). These source checks do not typecheck the schematic signatures or construct the missing family. Check actual pinned imports by `lake env lean <isolated-candidate>.lean` once a usable matching build exists. For each theorem that has a checked body, also run `#print axioms <declaration>` in that isolated module. Verify exact rank on real and complex fibres, the two successive existential/universal quantifiers in P01.05, and the use of the same `K`, physical derivative and material mark on both sides. Only the test subspace D needs to be finite dimensional in the universal pencil signature. P02 leaf verification must check both sources and targets of intertwiners and the sign action in the Fredholm index. P05 must check the *ambient* ordinary open and dehomogenization, not only the smaller definite slice.

### Reproducible scratch check (Std only)

The exact file below was compiled with `lean --version` reporting 4.35.0, x86_64-unknown-linux-gnu, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Save the block as `Numeric.lean` and run `lean Numeric.lean`. Locally the command was `/workspace/scratch/17c4b3643eda/toolchain/lean-4.35.0-linux/bin/lean proof_work/Numeric.lean` from the workspace root. Exit status **0**, source SHA-256 `701a650c4347707c3822b293feb2b288f3b7549a0b454c71da2050418eece1cc`. This is an arithmetic leaf receipt. It is independent of Mathlib and of the project build.

```lean
import Std

namespace SignedPencilsScratch

/- This statement only checks the arithmetic in the simultaneous physical election. -/
theorem election_cost (n : Nat) (hn : 12000 ≤ n) :
    2*n + n/20 < 3916 * (n / (17*96)) := by
  omega

theorem symmetric_bad_codim : ((96-8)*(96-7))/2 = 3916 := by decide

theorem alternating_bad_codim : ((96-2)*(96-3))/2-2 = 4369 := by decide

/- In the RP argument, a positive multiple cannot be strictly smaller than its divisor. -/
theorem annihilator_exclusion (m I : Nat) (hI : 0 < I)
    (hsize : I < 2^(m-1)) : ¬ (2^(m-1) ∣ I) := by
  intro hd
  have := Nat.le_of_dvd hI hd
  omega

/- Double an affine budget with positive initial argument. -/
private theorem double_affine (x y : Nat) : x+x+y ≤ (x+y)+(x+y) := by omega

private theorem budget_aux (a b k : Nat)
    (h : 9*(a*(k+3)+b) ≤ 2^k) (t : Nat) :
    9*(a*(k+t+3)+b) ≤ 2^(k+t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    have small : k + (t+1) + 3 ≤ (k+t+3) + (k+t+3) := by omega
    have scaled := Nat.mul_le_mul_left a small
    rw [Nat.mul_add a (k+t+3) (k+t+3)] at scaled
    have twice := Nat.le_trans (Nat.add_le_add_right scaled b) (double_affine _ b)
    have paid := Nat.mul_le_mul_left 9 twice
    rw [Nat.mul_add 9 (a*(k+t+3)+b) (a*(k+t+3)+b)] at paid
    rw [Nat.add_succ k t, Nat.pow_succ, Nat.mul_two]
    exact Nat.le_trans paid (Nat.add_le_add ih ih)

/- Integer half of the dyadic estimate for the r = 96 test-plane budget. -/
theorem dyadic_test_plane_budget (t : Nat) :
    9 * (7077888 * (32+t+3) + 516118) ≤ 2^(32+t) :=
  budget_aux 7077888 516118 32 (by decide) t

#print axioms dyadic_test_plane_budget
#print axioms election_cost
#print axioms symmetric_bad_codim
#print axioms alternating_bad_codim
#print axioms annihilator_exclusion
end SignedPencilsScratch
```

```
'SignedPencilsScratch.dyadic_test_plane_budget' depends on axioms: [propext, Quot.sound]
'SignedPencilsScratch.election_cost' depends on axioms: [propext, Quot.sound]
'SignedPencilsScratch.symmetric_bad_codim' does not depend on any axioms
'SignedPencilsScratch.alternating_bad_codim' does not depend on any axioms
'SignedPencilsScratch.annihilator_exclusion' depends on axioms: [propext, Quot.sound]
```

## Child contracts for elections, signed geometry and quadratic tests

As in the P02 table, each new leaf takes precisely the earlier leaves or external data named in its prerequisite column, together with the standing vector-space and smoothness conventions. Each numbered parent collects the terminal leaves of its row group. The fibre count in P01.02.c is a *bad-Grassmannian-parameter* result when directions vary; uniformity across marks first appears at P01.05.c.

| Leaf | Lines | Prerequisites | Required signature or quantitative output |
|---|---|---|---|
| P01.01.a | 1567–1575 | held symmetric inclusion, `C` onto | `dim K=n`; construct `M:Xℂ→ₗ(Xℂ→ₗKℂ*)`, `(M u b)Q=Q(u,b)`, identify the two kernels with `Rᵤ` and `K∩Wᵤ`. |
| P01.01.b | 1575 | P01.01.a, invertible pivot | `corank M(u′)=corank Schur(u′)` on the pivot domain; at an exact-`j` basepoint `dSchur(u)(η)ₐₜ=Qₐ(η,bₜ)` in the null bases and `dSchur(u)(u)=0`. |
| P01.01.c | 1573–1579 | fixed weighted coefficient, two readings, rank ≥3 | `∀ y y′∈E, ∃ H, ⟨A,H⟩=0 ∧ H r=y ∧ H r′=y′` (for each label). |
| P01.01.d | 1579 | P01.01.a, P01.01.c, active scores span `W*` | `∀ T:W→ₗE, ∃ Hᵢ, δC(H)=T`; in the graph chart `d(ker)_C(T)=−s T\|K mod K` with `Cs=id`. Hence its range is all `Hom(K,W/K)`. |
| P01.01.e | 1579 | P01.01.c, P01.01.d, compact slow base, smooth sphere bundles | `∃ finite rotation family ρ, ∀ z, onto(dρ→sphereTangents at z)` at the identity; compose with fixed-mark readings and `d(ker)` to give both submersions. |
| P01.02.a | 1588 | one- and two-vector bounds on complex `W` | `∀ L≤Wℂ*, projDim{[u] : ∃ b≠0,[ub]∈L}≤2J+dim L+2`; for `L=0` obtain the exceptional evaluation locus. |
| P01.02.b | 1575, 1590 | P01.01.a–b, `W→X*` onto at `u` | Fix `u`; the nonempty stratum of `K` with exact corank `j` has codimension `j²` in `Gr(n,W)` by moving frames and quotient. |
| P01.02.c | 1590 | P01.02.a–b, numerical tail | Allow directions in the onto locus for `j≥2S`: bad parameter cost `≥(2S)²−(n−1)`; for any direction, `M_K(u)=0` costs `≥n(n−J)−(n−1)`. A `t₀`-dimensional radial-null fibre costs `≥2+2t₀` by two independent score rows. |
| P01.03.a | 1592 | P01.02.a, P01.02.c, minimum complex stress rank | On a `t′≥t₀` candidate bad component a generic `L`-tuple has `⊕ Fᵢ` and `⊕ Uᵢ` direct; `Aᵤᵢ∩Ann K=Fᵢ`, so `Aᵤᵢ` meets the sum of other `F`s only in 0. |
| P01.03.b | 1594–1598 | P01.03.a, onto evaluations | `dim (X₀∩Wᵤᵢ)=h−(j*−jᵢ)` and the incidence for `Rᵢ,Uᵢ,K` at fixed directions has dimension `≤nh−Σjᵢ²`. Count ordered row frames before quotient. |
| P01.03.c | 1599–1603 | P01.01.b, P01.02.c, P01.03.b | A nonzero failed-Schur witness costs at least `l′−1−(j*−jᵢ)−J` equations for a nominated row; witness dimension `jᵢ²−1`. Summing and recovering `Lt₀` gives bad-`K` codimension `≥L(l′−J−2LS−d)` for each test space. |
| P01.03.d | 1586, 1603 | P01.02.a–c, P01.03.c | At each fixed mark remove the bad-`K` loci; for every surviving `K` take the fibre closure `A` with the P01.03 contract. If every pencil value is singular, on a constant least positive corank open the Schur block vanishes, contradicting transversality. |
| P01.04.a | 1605–1614 | P01.03.a–d applied at `tᵣ` with `L=4`, restricted Schur onto | Choose pair by pivot. `P→ℂ^(2r)` of the linear readings is onto; after freezing them every row still has difference space `V₀` of dimension `≥h−3r−2p`. |
| P01.04.b | 1615 | P01.04.a, any `p` labels span `P`, erasure and mask bounds | For `Λ≠0`, at most `p−1` labels have `Λvⱼ=0`; choose `dim V₀` surviving independent square scores. Fixed-witness linear constraints on the row-frame chart have rank `≥dim V₀`. |
| P01.04.c | 1615–1617 | P01.04.b, four-direction incidence, numerical tail | Include `2r²−1` witness parameters per group. Recover `4tᵣ` direction-fibre dimensions. Outside a bad-`K` locus costing `≥4(h−3r−2p−2r²+1)` the direction closure of the complex all-pairs failure has `dim B≤n−r²−2`. |
| P01.05.a | 1617 | P01.02.c, P01.03.d, P01.04.c, complex incidence and fibre dimension strata | Define constructible exceptional parameter projections over qualifying numerical base data; `dimℝ Z(ℝ)≤dimℂ Z` for each resulting real-defined constructible stratum. Complex witnesses are already eliminated here. |
| P01.05.b | 1617 | P01.05.a, smooth real stratifications of images/projections | For smooth material data mapping into possibly varying base strata, cover the pullback of each bad fibre by countably many smooth parametrizations, with at most `nh−e` variables extra to material parameters. Prove using constant-rank charts and a local smooth retraction. |
| P01.05.c | 1579, 1617 | P01.01.e, P01.05.b, `e>n+1+p`, Sard | `∀ neighborhood V of 0, ∃ ρ∈V, ∀ z, K(ρ,z) outside all first-election loci` for the one finite slow sphere-rotation model. Retain the stronger proof output that its bad union has Lebesgue measure zero in the small ball; two independently dense choices alone would not imply joint avoidance. |
| P03.01.a | 1916–1920 | elected P01.05.c, real inertia, Grassmann incidences | For either sign of a nominated unit stress, `∃ real D`, `dim D=k`, definite on `D`, `dim(A∩PD)≤k−d−2`, `dim(B∩PD)≤k−r²−2`, generic transversality and some invertible value in `D`. |
| P03.01.b | 1921 | P03.01.a, P02.07.a, `d+1≤k` | Select a real `(d+1)`-plane in `D` missing complex `A` with transverse good rank strata. Obtain a real nonzero direction of corank `j≥r` and its onto real Schur derivative on that plane. |
| P03.01.c | 1921 | P03.01.b, P01.01.b, real submersion theorem | By prescribing rank `j−r` in the Schur block produce nearby signed real exact-`r` points. The sheet in `PD` has dimension `k−1−r²`; `B∩PD` contains no relatively open piece. |
| P03.02.a | 1923 | actual onto `C`, P01.01.a | For `b∈Rᵤ`, `∃! λ_b, λ_b∘C=[ub]`; for `W′=C⁻¹(S₀ᵒ)` obtain `λ_b∈S₀ ↔ b∈N_{W′}(u)`. |
| P03.02.b | 1923 | P03.02.a, two-vector radical and minimum stress rank | `projDim{[u]:dim N_{W′}(u)≥2}≤dim S₀+J` by constant-rank pivots, differentiation and radial quotient. The union of radicals in an `H₀`-dimensional earlier left span has projective dimension `≤n−⌊.97n⌋+H₀−2` for `H₀>0`; for `H₀=0` the union is empty. |
| P03.02.c | 1923 | P03.01.c, P03.02.b, P01.04.c, tail | In each induction step avoid both low-dimensional loci and `A,B`; on that real high node, select a right pair satisfying the complex minor and real weak independence modulo the earlier span, via a real polynomial nonvanishing on a real open. |
| P03.02.d | 1923 | P03.02.a–c, actual limiting Euclidean normal Gram | Iterate for `G` groups, maintain direct left sum and all `2G` weak readings jointly independent. Normalize each pair in its positive physical Gram; prove all tested ranks invariant under that nonsingular change. |
| P04.01.a | 1927–1936 | actual full shape and its derivative in native chart, P03.02.a | For actual `e_b`, prove `f_Q(k)=−(DₖQ)(ξ,b)=⟨e_b,(DₖB̂)Q⟩` and the split into both held master terms and the common-character masked residual cubic. This uses the native `D_fast=Σ dΨₐ∂θₐ`. |
| P04.01.b | 1939 | P04.01.a, a smooth fixed-rank orthogonal projector, smooth coordinate change | On `Q∈K`, `(DΠ)Q=−B̂†(DB̂)Q`; for `x=φ(y)` derive `f′ₐ(k)=fₐ(Lk)+ξD²φ[k,L⁻¹Xₐ]` and the corresponding transformation law for a Hessian with positive imaginary part. |
| P04.01.c | 1941 | P03.02.d, nonzero discrete cubic minors, elementary Euclidean Gram inverse | For every prescribed `2r²`-vector `Y` and weak component in group `i`, `sⱼ=mⱼRⱼᵗ(Σmₗ²RₗRₗᵗ)⁻¹Y` produces `Y`. Solve all `2G` readings at each label with one simultaneous right inverse, including zero masks. |
| P04.01.d | 1931–1936, 1941–1948 | P01.01.c–e, P04.01.a, P04.01.c | Realize all the solved angle-derivative readings fixing every value at the mark. Conclude independent variations of both complex contraction arrays, hence of all three real alternating forms and the symmetric form. |
| P04.02.a | 1948 | real alternating trilinear evaluation of three two-forms | `∀a, rank (A a,B a,J a)≤2 → ∃ α∈ℝ³, α≠0 ∧ rank(α₁ A+α₂ B+α₃ J)≤2`, by the wedge argument at maximal evaluation rank 0, 1 or 2. |
| P04.02.b | 1948 | P04.02.a, rank-stratum dimensions | The two bad components cost `3916` and `≥4369`; with independent group targets the all-fail product costs `≥3916G`. |
| P04.02.c | 1948–1950 | P04.01.d, P04.02.b, P01.05.b–c (including small-ball measure-zero avoidance), compact unit-stress mark family | Smoothly continue the groups by Schur pivots depending on zeroth-order data. Use finite smaller patches, submersion and Sard for `3916G>2n+p`, re-excluding the first bad loci in the same parameter ball. Obtain one final coefficient field. |
| P04.03.a | 1952 | P04.02.c, inertia of `S′`, independence of 3 rows | After conjugation choose `a,c₀,c₁` as in the construction; `Ω=0`, `T>0` and `Im T₁₂` crosses zero with nonzero derivative. For small `t≠0`, the compatibility polynomial has simple nonreal root `b` by its derivative along `conj b`. |
| P04.03.b | 1954 | P04.03.a, P03.01.b–c, real Schur submersion on definite `D` | On a smaller closed `t`-interval away from zero, lift a small rank-`r−2` block with prescribed left and right kernels to an actual ordinary node; continue the simple root, sign, weak floors and positivity. |
| P04.03.c | 1956 | P04.03.b, real symplectic complement and Darboux pairs | Extend the positive isotropic two-plane `span{(Xₐ,fₐ)}` on a pivot patch to a positive Lagrangian graph. `∃ H, Hᵗ=H ∧ Im H>0 ∧ ∀a∈{1,2}, H Xₐ=fₐ`, with smooth local dependence. |
| P04.03.d | 1952, 1954, 1956–1957 | P04.03.a–c, two-column Hermitian Gram | `tr=4 Im T₁₂`, product `=−4 det T`, hence `√R−1/√R=2 Im T₁₂/√det T` and a nonzero angular ratio derivative persists after opening. Select endpoints in a regular interval bracketing a positive quadratic irrational. |
| P05.01.a | 1959 | P04.03.b, full ambient Schur derivative from P01.05.c, analytic inverse function theorem | Get analytic coordinates `(Z,y)` on the full ambient chart and an open ordinary host of projective dimension `n−5` using 4 independent pivots, with all other ambient angular coordinates free. |
| P05.01.b | 1959–1961 | P05.01.a, analytic continuation on connected real analytic charts, SVD, connected real Stiefel manifolds of frames of codimension 2 | The rank-`r−2` slice inside the open Frobenius ball times the free ball is connected and its closure *inside that product* contains every lower-rank point. Continue an analytic quadratic vanishing on a nonempty ordinary open to that closure. |
| P05.01.c | 1961 | elementary coordinate matrices and real polarization | For all free coordinates, homogeneous forms of degrees 0, 1, 2 vanishing on the rank-`≤2` matrix cone times the full free space are zero. Evaluate on axes and pairwise sums. No analytic or pencil hypothesis enters this leaf. |
| P05.01.d | 1961 | P05.01.b–c, analytic coordinate change, `r−2≥2` | A nonzero ambient homogeneous quadratic dehomogenizes to a nonzero degree-`≤2` polynomial. Its first nonzero Taylor term, after invertible coordinate change, would vanish on the cone by radial testing; contradiction. |
| P05.02.a | 1963 | P01.01.b at an ordinary transverse point, block determinant formula | The first nonzero determinant term at an ordinary double is `det(complement) det(dSchur(η))`; choose `η` mapping to the identity `2×2` matrix to prove the determinant Hessian quadratic nonzero. |
| P05.02.b | 1963 | P05.01.d, compact smaller charts and unit quadratic sphere | Each restricted unit quadratic has a finite nonzero directional derivative at each interior point; a finite cover supplies one maximum order and a positive minimum floor, including order zero. Positive smooth normalization preserves the first nonzero order. |
| P05.02.c | 1963 | one-dimensional divided-difference mean-value theorem, product integration | On a box with `abs(∂ₑᵃ f)≥c>0`, `a≥1`, bound directional sublevel length by `Cₐ(t/c)^(1/a)` using `a+1` separated sublevel points; integrate to bound volume. Handle `a=0` separately. |
| P05.02.d | 1963–1965 | P05.02.a–c, P04.01.b, P04.03.c–d, smooth dependence of finite Schur/root/graph equations | Persist all finite angular derivative floors, sublevels, weak speeds, signs and ratio endpoints on a common sufficiently small neighborhood of the physical low jet. Window 7 must place its installed map in this neighborhood. |


## 2026-12-05 continuation of the same subgraph

The fixed batch and exact implemented signatures are in `continuation-batch-1.json` and its Lean sources; import edges are in `continuation-import-edges.json`. The recorded local graph now distinguishes complete independent kernel proofs from partial implications and open producers. See `CONTINUATION.md` and `CONTINUATION_AUDIT.md`. The general P02.07 high-corank theorem and the global embedding theorem are still open; public interfaces remain unfrozen. A direct binomial bound proves P02.05.b without the optional recurrence. The closed-refinement theorem proposes a closed-set route for P02.06.a, while actual spectral bundles and tensor exactness remain explicit obligations.

## Continuation batch 2: verified internal edges

The exact internal Lean import edges are recorded in `continuation-import-edges-2.json`. The frozen source manifest contains 23 production modules and one aggregate audit. The actual root Lake build, selected Lake build and all 24 direct file checks passed; the aggregate audit exactly matches 105 public declarations (76 theorems), with only `propext`, `Classical.choice`, and `Quot.sound`. All recorded source hashes were unchanged. These checks do not prove the root target proposition.

- P02.04.a: actual pencil coordinates → Lipschitz ordered singular values → antipodal projective gap cover → separated polynomial Gram projector → local image charts and local unit representatives. The true tautological tensor, same-pencil complementary inverse and complexification remain explicitly outside this batch.
- P02.03.a/d: actual algebraic tensor kernel/cokernel equivalences → continuous finite Hilbert tensor Fredholmness → intertwining of actual actions → tensor index trace. Actual finite direct-sum traces and constant-line index one are separate proven consumers; actual Koszul harmonic identities are still required.
- P04.03.c: actual marked Gram and compatibility → positive isotropic span → nondegenerate conjugate double. Graph coordinates, symmetric interpolation correction and openness of strict imaginary positivity are checked. This batch does not assume these consumers produce the half-dimensional extension or its smooth dependence.
- P04.03.b: the actual compatibility quadratic and nonzero crossing derivative → one common smooth implicit branch and local uniqueness. The prescribed same-frame Schur block and physical floors are retained upstream obligations.

The first still-unclosed geometric passage in fixed source order is TeX 1651–1657: actual topological bundle-group equality must yield a common stabilizing bundle, then finite trivial stabilization. No arbitrary commutative-ring assumption replaces that producer. The gap-bundle/exterior identity and closed-cover nilpotence also remain genuine geometric obligations. The public DAG and shared interfaces remain unfrozen.


## Third continuation: genuine geometric and physical producers

The 30 frozen production files in `continuation-batch-3.json` have actual
matching-SHA individual Lean successes. The aggregate audit and complete
publication checks are recorded separately; no pending command is evidence
of success. The original mathematical dependency graph remains unfrozen.

- P02.01.a: actual finite projector isomorphisms and their direct-sum monoid;
  actual compact-bundle splitting by finite charts/partition of unity;
  genuine finite complement and replacement of a given common stabilizer
  by a finite trivial one. The actual group equality must still produce
  that stabilizer in the subsequent group-completion consumer.
- P02.01.b: actual complex tautological projection and continuous antipodal
  pullback frame. A true equivariant stable symbol and its Toeplitz consumer
  are subsequent producers, not fields of this line model.
- P02.04.a: literal real tautological tensor source, its continuous projector,
  same-pencil descended map and same-pencil continuous complementary inverse;
  genuine complex scalar extension and preserved image dimension. The
  small/large projectors add to the full twisted projector, not the identity
  on its larger ambient Hom space. Actual bundle classes/exterior powers
  remain connected obligations.
- P02.03.a/d: actual invariant-sector kernel/cokernel equivalences from
  B03 CP12 give the same Fredholm trace's compact and composition identities.
  Actual exterior parity sums are constructed; the separately published
  CP13 character and the genuine Hardy/Koszul operator identification remain
  separate consumers/producers.
- P03.02.d: each actual group keeps its own direction and right kernel while
  all readings use the same W,C; quotient independence extends the common
  family. True full-normal Gram normalization preserves the same spans.
  Election on the signed sheet is still required.
- P04.01.a: one unique actual normal lift supplies all derivative pairings
  for the same onto measurement and kernel section; the moving row-change
  term vanishes there. The complete physical master/residual cubic table
  still comes from the actual installed source.
- P04.03.b/c: actual B01 submersion lifts prescribed center-line-zero Schur
  families; genuine positive Lagrangian completion and the explicit pivot
  correction yield one common smooth marked Hessian neighborhood. The
  original selected physical block, its same left/right frames and speed
  floors are distinct from this generic lifting/graph construction.

The actual speed condition in TeX1954 uses TeX2213–2216 and 2551–2552:
`E_* A_C e` is bounded below through its preserved weak projection.
`PHYSICAL_SPEED_PLAN.md` records the exact local comparison and its still
required installation inputs. An unweighted positive Gram is insufficient
when the limiting multiplier degenerates. Matrix-to-phase attachment,
actual K-ring operations, exterior identities and the closed-cover tensor
complex are developing files outside the third frozen manifest.
