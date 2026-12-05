# Cutoff defect for the half-Hermitian kernel of two supplied slots

The proposed source `HermitianKernelCutoff.lean` would export one theorem.
W4 supplies the Hermitian pairing at the point of observation, and W6k
supplies the outer scalar cutoff on a kernel. The kernel here is the
specified half-Hermitian contraction of two centered Schwartz arrays at
the same site. TeX 2971–2985 and 3022–3024 concern the fixed manuscript
`60a95780c6dbbfca98a43b67b6837965cf17ff1d`.

```lean
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem halfHermitianKernel_cutoff_defect_jet_le {O : Set E} (hO : IsOpen O)
    {x : E} (hx : x ∈ O) {d ell R A : ℝ} (hd : 0 < d) (hdell : d ≤ ell)
    (hR : 0 < R) (hA₀ : 0 ≤ A) (p : E) (χ : E → ℝ)
    (f g : 𝓢(E, EuclideanSpace ℂ ι)) (K N J : ℕ)
    (hχ : ContDiffOn ℝ J χ O)
    (hone : Set.EqOn χ (fun _ => 1) (O ∩ Metric.ball p R))
    (hA : x ∉ Metric.ball p R → ∀ i ≤ J,
      ell^i * ‖iteratedFDeriv ℝ i (fun y => χ y - 1) x‖ ≤ A)
    (j : ℕ) (hj : j ≤ J) :
    let H : E → ℝ := fun y => (1/2 : ℝ) *
      hermitianReal (centeredProfile d p f y) (centeredProfile d p g y)
    packetWeight d x p ^ K *
      (d^j * ‖iteratedFDeriv ℝ j (fun y => (χ y - 1) * H y) x‖) ≤
      (d/R)^N * (2^J * A *
        ((2^J * (schwartzPacketPrice (K+N) J f * schwartzPacketPrice 0 J g)) / 2))
```

1. Reuse `centeredProfile_contDiff` and `hermitianReal_eq_inner` on the
   restricted real Hilbert space of complex slot arrays. The displayed
   H is smooth on O. At each grade `i ≤ J`, directly use W4
   `separated_neutral_packet_jet_le` with `s = Set.univ`, constant unit
   carrier `u = 1`, the same center p in both slots, and `L = 0`.
   `carrierPairWithoutDouble_eq_half` identifies its entire function
   with the literal H above. Rewrite before differentiation and use
   `iteratedFDerivWithin_univ`. The W4 bound already has its factor 1/2,
   including at grade zero. Its separation weight is one, and its two
   prices are `schwartzPacketPrice (K+N) i f` and
   `schwartzPacketPrice 0 i g`.
2. For each profile and fixed decay exponent m, increasing i to J enlarges
   the finite seminorm index set. Apply `Finset.Iic_subset_Iic.mpr` to
   `(m,i) ≤ (m,J)`, then `Finset.sup_mono` to the existing seminorm family,
   evaluate at the profile, and multiply by nonnegative `2^m`. The
   pointwise prices and the factor `2^i` are nonnegative and increase to
   the displayed grade-J prices. This produces the entire raw exterior
   table for H without assuming any bound on H or its jets.
3. Instantiate the already checked `observationKernel_cutoff_defect_jet_le`
   with this H and its just-proved budget B, including its exact /2. The
   outer `2^J` comes from the scalar cutoff Leibniz estimate. The inner
   `2^J` comes from the Hermitian product of the two profile jets.

An arbitrary unit carrier can be handled by the existing W4 identity.
For `‖u y‖ = 1` on O, `carrierPairWithoutDouble_eq_half` identifies H(y)
with the real Euclidean pairing of the two real carrier slots after
subtracting the full doubled term
`((u y)^2 * ∑ i, (centeredProfile d p f y) i * (centeredProfile d p g y) i).re / 2`.
Equality holds on the whole open buffer before differentiation, regardless
of carrier regularity. The proposed theorem needs no carrier input or
additional public identity.

The duplicate scan found W4 `separated_hermitian_packet_jet_le` and
`separated_neutral_packet_jet_le` for the uncut slots, and W6k for a
supplied kernel with a raw exterior table. Neither output is the displayed
half-Hermitian cutoff defect priced by the given Schwartz profiles.
The arrays are supplied slots. Their identification with the complete
physical velocity, variation with the center, tensor transport, and
integration against the spatial and angular law are separate steps.
