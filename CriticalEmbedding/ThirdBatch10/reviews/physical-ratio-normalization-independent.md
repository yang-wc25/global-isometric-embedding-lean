# Review of the physical spectral-ratio normalization

Reviewed the 4175-byte proof note, SHA-256 4eeaa43d94c90df3ab591899ae32bc3dcbf4023da2dfeea785dc27734ef1dc48. The variable a below is the signed imaginary cross entry, d the positive real Gram determinant, and R(u) = spectralRatio u 4. I checked the manuscript at 1952, 1954 and 1956–57 and recomputed the six baseline Git blobs from the B06 source bytes against recon/tree.json for d168aac74c00c613596481203a011b8d9bff09c8.

| B06 module | Bytes | Git blob |
| --- | ---: | --- |
| SpectralRatio | 6197 | 3b50d716d522684150ce03b75f94220609168e6b |
| GramEigenvaluePair | 5111 | 8fc59620f870a7b902f93f64cd2b4fae77cfaaaa |
| PhysicalPairSpectrum | 4332 | f428d9aa46836c32ad9dba75f805fe0ea62f7e73 |
| QuadraticRatioBracket | 9413 | cbf5823163e987b9ec3fc940c276271f23bfb845 |
| PhysicalRootWindow | 9798 | 568a984ac508c0d95960538fa9a5b163032253f4 |
| PhysicalRootReserve | 6368 | ebb2d28ebc2c2751a01019c4954f1ab5f8ec75d1 |

**Normalization.** For d>0 put u=2a/√d. The square formula in SpectralRatio 76 gives spectralRatio a d = R(u), since √(u²+4)=2√(a²+d)/√d. Given genuine ambient derivatives of both a and d at the same parameter, positivity of d persists locally. Differentiating gives u′=(2da′−ad′)/(d√d) and (R∘u)′=R(u)(2da′−ad′)/(d√(a²+d)). The outcome also has the form 2R(u)u′/√(u²+4). Bounds |a|≤A, 0<δ≤d≤D and |2da′−ad′|≥γ>0 give |u|≤2A/√δ and |u′|≥γ/(D√D). Both estimates apply pointwise throughout the window on which their premises hold.

**Two base points.** At the marked crossing in manuscript 1952, a(0)=0, a′(0)≠0 and d(0)>0, so the normalized reading and the ratio both have derivative 2a′(0)/√d(0). A genuine C¹ family sustains a positive absolute slope on a smaller interval. QuadraticRatioBracket 85 is precisely the affine a(t)=t version and gives signed slope greater than 1/√d(0); the sign and any rescaling must be respected when choosing a physical coordinate. The continuation window uses a nearby nonzero t₀: its him hypothesis asks for a nonzero imaginary cross entry there, its hfloor asks for a positive signed slope of the **model ratio** throughout the outer interval, and hcenter identifies the quadratic target at t₀. Thus the Reserve call itself cannot be based at the zero crossing. This matches manuscript 1952's simple-root test at small t≠0 and 1954's continuation of that root.

**Failure of a proposed shortcut.** For a(t)=1+t and d(t)=(1+t)² on [0,1], a′=1, 1≤d≤4 but u=2 and R(u) is constant. This only rules out using |a′|>0 in lieu of the numerator or ratio slope away from the zero crossing. It has no bearing on the manuscript's transverse zero or on the assertion of Theorem 1.

**Existing physical output.** GramEigenvaluePair 55/79 identifies positive and negative spectral values of the same two-column operator and their normalized ratio. PhysicalPairSpectrum 63 transports that ratio as a germ under the local symmetric-Hessian, interpolation and semidefinite-weight hypotheses. PhysicalRootWindow 27/65 gives one inner interval for all parameters sufficiently near p₀. PhysicalRootReserve 18/48–65 gives ρ>0 and the same interval [L,R] for every dist(p,p₀)≤ρ, with ambient slice derivative of the continued actual weighted ratio strictly larger than μ/2. It also bounds both spectral magnitudes away from zero and from above. These are conditional B06 conclusions, requiring the matching, compatibility, positivity, regularity, floor and target data in their signatures.

If an application identifies the longitudinal sampling coordinate and the measurable representative of that same actual ratio on the box, N01 takes c=μ/2 directly. The original sampling law, admissible transverse set, mass/density and any simultaneous chart requirements remain input to that application. To transport an ambient derivative at a boundary point one needs a true neighborhood comparison; equality on a measurable restricted box already suffices to transport its pushforward law. This audit adds no public declaration and supplies no native result.
