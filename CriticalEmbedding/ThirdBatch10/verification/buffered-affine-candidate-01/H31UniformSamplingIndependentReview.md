# Independent review of H31 sampling constants and source laws

I read both complete handoffs, 4559 B (Git 5e070e27b8043fd4bb4a96552a4a5a0998e08c26) and 4636 B (036e0b055d7f380a3c0036a5f8f2a516392f9620). I checked the same H31 output at 8b710414, the measure APIs at Mathlib 56a00585, and freshly read fixed TeX 2426–2443, 2801–2830, 2844–2855 and 2888–2897.

H31 gives one F, τ, K and Icc. Smoothness makes τ continuous on K. Extending by t₀ on Kᶜ gives a Borel center. The map y ↦ τ̃(p(y)) needs only measurable p. For y in the retained B, the closed time box must lie in [L,R]. Each ambient time germ then lies in the open regularity region around its image, even at an endpoint. The derivative in t holds p and the center fixed and pays a once, giving a·m/2. Shrinking B needs a new law bound on the retained box or explicit accounting for the complement.

Q ≤ D • σ gives Q ≪ σ even for D=∞, since ∞·0=0. AEM on σ descends to Q and extends to D • σ. Map monotonicity followed by map_smul and the reference bound gives Q.map Φ ≤ (D·C₀) • volume. D=0 forces Q=0. Infinite constants still control null sets, but a finite numerical probability estimate needs the stated product control. On Ω, T is AEM for Q₀, Φ is AEM for Q=Q₀.map T, and G agrees with Φ ∘ T almost everywhere for Q₀. Thus map_map_of_aemeasurable and map_congr give precisely the law of G under Q₀. No global measurability, probability normalization or σ-finiteness of μ is assumed.

For each fixed p, F(p,τ)=α and endpoint gaps >e give e<M(τ−L) and e<M(R−τ) if F(p,·) is M-Lipschitz on the corresponding time segments. The positive lower derivative alone gives the opposite comparison. TeX 2437–2438 describes a broad angular ball. If the estimate holds only locally, use a common time radius r₀ on which the needed segments stay inside the guard. Any w<min(r₀,e/M) then works. An angular radius must first be converted to time by a uniform actual speed bound; the Lipschitz constant in time also includes that speed. The same elected center and opened ratio germ remain physical inputs.

For the scalar bad event the factor 4(2N+3)·D μ(B)/(r_S c) is uniform when this combination and the ratio range are bounded uniformly in the admitted labels and h. Each stratum has its own prescribed joint bounded normalized density. An affine image of a fixed positive-mass stratum preserves its mass under that source pushforward. Newly conditioning on a positive-mass h-dependent set instead costs 1/Q_h(S_h), which may diverge. The disk example checks why a uniform conditional density on every transverse fiber need not exist.

The 3494 B A1 body is anonymous. Its argument can be repeated with the public C5 candidate once the required source is available, and A1 has no exported result to invoke by name. This is a mathematical and source review only. It supplies no Lean run, new declaration, physical source or proof of Theorem 1.

Signed: independent audit, ThirdBatch10.
