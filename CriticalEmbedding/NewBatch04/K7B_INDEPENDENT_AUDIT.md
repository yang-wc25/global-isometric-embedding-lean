# Independent audit of polynomial differentiation in Hardy coordinates

`HardyDerivative.lean` contains one public theorem, `CriticalEmbedding.NewBatch04.polynomialHardy_pderiv_monomial`. Its source SHA-256 is `9e356a6030912aff4a2e497722bab090831275eef50b186de421cfc825cc0e7d`. For every coordinate $j$, exponent $\alpha$ and complex coefficient $c$, the image under the actual polynomial coefficient injection of $\partial_j(c z^\alpha)$ equals $(|\alpha|+m-1)S_j^*J(c z^\alpha)$. The degree is that of the input monomial.

If $\alpha_j=0$, both the derivative and the backward shift vanish. This includes the constant monomial in one variable, where the degree scalar is zero. Otherwise put $\beta=\alpha-e_j$ and $t=|\beta|+m$. The index $j\in\mathrm{Fin}(m)$ implies $m>0$, so $t>0$. N1 gives $d_\alpha=w d_\beta$ for the positive monomial normalization, where $w^2=\alpha_j/t$. Applying $tS_j^*$ to the image of the input monomial therefore gives $t w^2 d_\beta c=\alpha_j d_\beta c$, exactly the normalized derivative coefficient. The coefficient $c$ is arbitrary and is carried without conjugation. In zero variables there is no $j$ to test. The result concerns individual polynomials and does not assert that differentiation extends to a bounded operator on the whole Hilbert space.

| Receipt | Result | Tracked source files | Raw log SHA-256 |
|---|---|---:|---|
| `k7b-derivative-02` | Strict source compile, exit 0 | 7 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `k7b-build-02` | Explicit Lake build, 2554 jobs, exit 0 | 7 | `3eeea9b578734b778d50ee708f033cbfce3cd54ddb4fb9c53f88c5ef266e5840` |
| `k7b-axioms-02` | Fresh native query, one result, exit 0 | 9 | `7b37f39e3c0916fac4d0a3175706207cd343ce1539e7d75b0abdcc7463e654ef` |

I independently recomputed the three raw hashes and the tracked source hashes before and after compilation. The one source declaration, target manifest, native query and native output agree. Its native closure consists exactly of `propext`, `Classical.choice` and `Quot.sound`. The first strict attempt failed during elaboration of the exponent conversion and the type of a coefficient single. The successful source makes both explicit. K7b production and checks remain outside the fifth packet.
