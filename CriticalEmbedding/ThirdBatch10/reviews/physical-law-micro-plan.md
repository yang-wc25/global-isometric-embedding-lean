# Same-source weighted-column reading

1. Expand each entry of T=phaseRowGram X F into finite sums of products of measurable entries and their conjugates. Use Finset.measurable_fun_sum and the continuous real-linear conjugation.
2. Matrix.det_fin_two, real and imaginary parts, Real.sqrt, absolute value and total real division give a globally measurable raw reading g=spectralRatio (T 0 1).im T.det.re, including d=0.
3. Apply map_restrict_prod_Icc_le_of_abs_deriv_ge to g with the stated ambient derivative floor at every point of each closed slice, endpoints included.
4. For the same restricted product measure σ, apply sqrtWeightedColumns_gram_eq_phaseRowGram at each good point of hphase. Unfold gramCross and gramDet to obtain h : r =ᵐ[σ] g.
5. The measurable representative gives AEMeasurable r σ by congruence with h.symm. Measure.map_congr h transfers the bound from step 3. A pointwise graph on the box supplies hphase via ae_restrict_mem; H needs no measurable extension. The derivative always belongs to g.
6. The result concerns a total scalar. Actual signed branch identification needs positive determinant upstream. Source density remains a separate B07 input. After registration and two phase-one readbacks, check the anonymous target, exact-source strict run, same-body private full type/universes and axioms, then default Lake in one serial run.
