# Two coordinate identities on the actual Hardy–Koszul tensor space

The proposed `KernelCoordinates.lean` has two public statements in `CriticalEmbedding.NewBatch04`. Its project import is the root's `HilbertVacuum.lean`, which in turn uses K5 `HilbertKoszul.lean` and B03 `CompactParametrix/TensorEuclidean.lean`. Use `open scoped TensorProduct` and `open CriticalEmbedding.CompactParametrix`. Both statements apply in every dimension.

```lean
theorem hardyKoszul_inner_single_tensor {m : ℕ} (a : HardyIndex m) (s : Finset (Fin m))
    (x : HardyKoszulSpace m) :
    inner ℂ ((lp.single 2 a (1 : ℂ) : HardySpace m) ⊗ₜ[ℂ]
      (EuclideanSpace.single s (1 : ℂ) : ExteriorHilbert m)) x =
      (tensorEuclideanEquivPiLp ℂ (HardySpace m) (Finset (Fin m)) x s) a

theorem hardyKoszul_eq_smul_vacuum_of_nonvacuum_inner_eq_zero {m : ℕ}
    (x : HardyKoszulSpace m)
    (hx : ∀ (a : HardyIndex m) (s : Finset (Fin m)), 0 < degree a + s.card →
      inner ℂ ((lp.single 2 a (1 : ℂ) : HardySpace m) ⊗ₜ[ℂ]
        (EuclideanSpace.single s (1 : ℂ) : ExteriorHilbert m)) x = 0) :
    x = ((tensorEuclideanEquivPiLp ℂ (HardySpace m) (Finset (Fin m)) x ∅)
      (0 : HardyIndex m)) • hardyKoszulVacuum m
```

## Source and verification dependencies

| Step | Actual object and proof |
| --- | --- |
| Test coefficient | Write `U := tensorEuclideanEquivPiLp ℂ (HardySpace m) (Finset (Fin m))` locally. B03 `tensorEuclideanEquivPiLp_symm_single` identifies the tensor in the first slot with `U.symm (PiLp.single 2 s (lp.single 2 a 1))`. Transport by `U.inner_map_map`. `PiLp.inner_apply`, `Finset.sum_eq_single`, `PiLp.single_eq_same` and `PiLp.single_eq_of_ne` reduce the exterior sum. `lp.inner_single_left` and `RCLike.inner_apply'` give `(U x s) a`. The normalized single has value `1` in each factor. |
| Only the vacuum has total degree zero | If `degree a + s.card = 0`, then `s = ∅` by `Finset.card_eq_zero`. For each `i`, `coord_le_degree a i` gives `a i = 0`; hence `a = 0`. This also holds when `Fin m` is empty. |
| Actual vacuum coordinates | Use the planned sixth K7c declaration `hardyKoszulVacuum_eq_tmul_single m` to rewrite the already-defined vacuum as `lp.single 2 (0 : HardyIndex m) (1 : ℂ) ⊗ₜ[ℂ] EuclideanSpace.single ∅ 1`. B03 `_symm_single` then gives `U (hardyKoszulVacuum m) = PiLp.single 2 ∅ (lp.single 2 0 1)`. The public K7c identity supplies the unit-to-empty-blade calculation once. |
| Vector reconstruction | Set `c := (U x ∅) (0 : HardyIndex m)`. Apply `U.injective`, `map_smul`, `PiLp.ext`, then `lp.ext` and function extensionality. At `(0,∅)` the equality is `c = c * 1`. At every other coordinate, the first theorem converts `hx` into a vanishing scalar; the same coordinate of the scaled double single is zero. The result fixes the phase of the coefficient explicitly. |

`KERNEL_COORDINATE_DRAFT.md` records the pinned source lines for these APIs. The input `hx` is an explicit hypothesis of the reconstruction lemma. A later kernel theorem must derive it from the energy split and the positive-degree pairing identity. Neither of these coordinate statements identifies a Dirac kernel on its own.

The implementation awaits the root's joint registration, and its build awaits a genuine `HilbertVacuum.olean` exporting the sixth identity. Verification will check this one production source with strict warnings, build its local Lake target, and run native signatures and `#print axioms` for exactly these two names. K7a's scalar weight proof and its build remain independent.
