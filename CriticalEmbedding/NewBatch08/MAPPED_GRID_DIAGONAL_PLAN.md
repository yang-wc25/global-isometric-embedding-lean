# The actual guarded metric diagonal at mapped native centers

The proposed root-coordinated continuation has one public declaration in `CriticalEmbedding/NewBatch08/FiniteGuardedMappedGridDiagonal.lean`. The two imports are the proposed `MappedGridCounting` and the existing `FiniteGuardedSampledDiagonal`. This plan precedes any code or claim for the new file.

G1–G3 count points in any target with `[NormedAddCommGroup F]`. On the present derivative endpoint the target chart `E` also has `[NormedSpace ℝ E]`, as required by the actual Schwartz profiles, tangent slots, centered positions, Fréchet derivatives and W7. It needs no inner product or finite-dimensional hypothesis on `E`. The value space `V` carries the real inner product used by the metric pair. Source lattice dimension `n` controls the spatial mass and shell exponent, independently of `E`'s dimension. The same restricted `AntilipschitzWith Cφ (D.domRestrict φ)` occurs once. No relation between `x` and `φ '' D` is required.

## Exact public header

```lean
theorem finite_guarded_mappedNativeGrid_metric_diagonal_jet_le
    {n : ℕ} {E V ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {d ell m Z Aq B0 : ℝ} (hd : 0 < d) (hell : 0 < ell)
    (hsmall : d / ell ≤ 1) (hm : 0 < m)
    (hZ : 0 ≤ Z) (hAq : 0 ≤ Aq) (hB0 : 0 ≤ B0)
    (φ : EuclideanSpace ℝ (Fin n) → E) (D : Set (EuclideanSpace ℝ (Fin n)))
    (Cφ : ℝ≥0) (hanti : AntilipschitzWith Cφ (D.domRestrict φ))
    (o : EuclideanSpace ℝ (Fin n)) (x u v : E) (a : {s : ℝ // 0 < s}) (had : (a:ℝ) ≤ d)
    (L : Finset κ) (J : Finset (Fin n → ℤ)) (bucket : κ → Fin n → ℤ)
    (hD : ∀ b ∈ J, nativeGridCenter o a b ∈ D)
    (hmap : ∀ i ∈ L, bucket i ∈ J) (f : κ → 𝓢(E, V))
    (I : Finset ι) (degree : ι → ℕ) (S : (Fin n → ℤ) → Set E)
    (ζ Q e0 : (Fin n → ℤ) → E → ℝ)
    (r : (Fin n → ℤ) → ι → E → ℝ) (C : ι → ℝ)
    (hdegree : ∀ a ∈ I, 1 ≤ degree a)
    (hsite : ∀ i ∈ L, φ (nativeGridCenter o a (bucket i)) ∈ S (bucket i))
    (hplateau0 : ∀ b ∈ J, ∀ y ∈ S b, e0 b y ≠ 0 → ζ b y = 1)
    (hplateauR : ∀ b ∈ J, ∀ a ∈ I, ∀ y ∈ S b, r b a y ≠ 0 → ζ b y = 1)
    (hbase : ∀ b ∈ J, ∀ y ∈ S b ∩ tsupport (ζ b), m ≤ Q b y + e0 b y)
    (hpriceR : ∀ b ∈ J, ∀ a ∈ I, ∀ y ∈ S b ∩ tsupport (ζ b),
      ell^degree a * |r b a y| ≤ C a)
    (hbudget : (d/ell) * ∑ a ∈ I, C a ≤ m/2)
    (hζ : ∀ b ∈ J, ∀ y ∈ S b ∩ tsupport (ζ b), |ζ b y| ≤ Z)
    (hQ : ∀ b ∈ J, ∀ y ∈ S b ∩ tsupport (ζ b), |Q b y| ≤ Aq)
    (h0 : ∀ b ∈ J, ∀ y ∈ S b ∩ tsupport (ζ b), |e0 b y| ≤ B0)
    (angularWeight : κ → ℝ) (hweight₀ : ∀ i ∈ L, 0 ≤ angularWeight i)
    (hfiber : ∀ b ∈ J, ∑ i ∈ L.filter (fun i ↦ bucket i = b), angularWeight i ≤ 1)
    (K k : ℕ) (hnK : n < K) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hpriceK : ∀ i ∈ L, schwartzPacketPrice K (k+1) (f i) ≤ A)
    (hprice0 : ∀ i ∈ L, schwartzPacketPrice 0 (k+1) (f i) ≤ B) :
    d^k * ‖iteratedFDeriv ℝ k (fun y ↦ ∑ i ∈ L, nativeMetricPairOn Set.univ
      (sampledPacketCoefficient (((a:ℝ)/d)^n)
        (guardedIntensity (ζ (bucket i)) (Q (bucket i))
          (finiteInnerCorrection I degree d (e0 (bucket i)) (r (bucket i)))
          (φ (nativeGridCenter o a (bucket i)))) (angularWeight i) •
        centeredPosition d (φ (nativeGridCenter o a (bucket i))) (f i))
      (sampledPacketCoefficient (((a:ℝ)/d)^n)
        (guardedIntensity (ζ (bucket i)) (Q (bucket i))
          (finiteInnerCorrection I degree d (e0 (bucket i)) (r (bucket i)))
          (φ (nativeGridCenter o a (bucket i)))) (angularWeight i) •
        centeredPosition d (φ (nativeGridCenter o a (bucket i))) (f i))
      u v y) x‖ ≤ (2*(8*(Cφ:ℝ)+1)^n) * 2^k * (Z^2*Aq + B0 + m/2) * (A*B) * (‖u‖*‖v‖)
```

## Dependency path

1. Apply `mappedNativeGrid_packet_shell_count φ D Cφ hanti o x a hd had J hD`. This produces actual dyadic shells around the arbitrary observation point in `E`, the corresponding two-sided weight bounds on `φ (nativeGridCenter o a b)`, and the counting table with exact cap `M = (8*Cφ+1)^n`. The selected spatial bucket set is `J`. `hD` is required for its members. The map and `D` are the same ones used to produce the shells; the observer is never pulled back through `φ`.
2. Specialize `finite_guarded_sampled_metric_diagonal_jet_le_of_bucket_counts` with `p b = φ (nativeGridCenter o a b)`, `mass = (a/d)^n`, these shell bounds and count, and its unchanged raw guarded intensity, angular fiber and `k+1` profile hypotheses. Every selected label uses its bucket's **mapped** point both to sample the literal finite corrected intensity and to center its real Schwartz position. Only actual labels need to lie in the bucket's pricing set `S b`. The two arguments of each self-pair are unchanged copies of that same position, and differentiation is with respect to the observation variable in `E`. No numerically supplied intensity bound, shell count, diagonal price, or maximum angular weight is introduced.
3. W7 internally consumes `finite_guarded_intensity_mem_Icc`, then feeds the actual samples to `sampled_metric_diagonal_jet_le_of_bucket_counts`, whose angular fiber count is weighted by `∑ω≤1`. The spatial mass occurs once. G3's already-summed bound does not carry the shell map required by this existing W7 API, so G2 is the direct input. No differentiation, finite summation or covector/metric law needs a new proof. The endpoint handles `n=0`, empty label/bucket sets, zero distortion constant and empty angular fibers under the written hypotheses.

This is the literal one-mass self-diagonal at mapped fixed sampling points from TeX 2982–2985 and 3081–3099. It is distinct from the full two-mass ordered-pair tensor, a Poisson/quadrature accuracy statement, or a normal-shape metric identification. Source chart transitions and their inverse bounds, changes to angular laws, Jacobian factors in physical integrals, transport of jets under an observation-coordinate change and identification of a diagonal with a selected carrier mean remain upstream. B09's actual normal shape and B01's host/sublevel estimates continue to serve their original producers. The existing single-grid consumer `finite_guarded_nativeGrid_metric_diagonal_jet_le` fixes centers in the native source coordinate space. This continuation samples the positions and the raw fields at the specified mapped points in the observation chart.
