# Hardy–Koszul homotopy weights in each exterior degree

The proposed file `CriticalEmbedding/NewBatch04/HomotopyWeights.lean` has eight public declarations in `CriticalEmbedding.NewBatch04`. Its only direct project import is `CriticalEmbedding.NewBatch04.HardyModel`. For `a : HardyIndex m`, put `k = degree a`. The real factor `(k + m - 1) / (k + q)` multiplies the adjoint shift in the proposed normalized homotopy on input bidegree `(k,q)`. `K7_REUSE_DRAFT.md` gives its derivation using the published `hardyMonomialNorm_raise` and `hardyShift_adjoint_single_raise`. This leaf supplies the bounded Hardy factor for that later calculation.

## Public interface

The following declarations use Lean's real division, including `x / 0 = 0`.

```lean
def koszulHomotopyWeight (m q : ℕ) (a : HardyIndex m) : ℝ :=
  ((degree a : ℝ) + m - 1) / ((degree a : ℝ) + q)

theorem koszulHomotopyWeight_nonneg {m : ℕ} (hm : 0 < m) (q : ℕ) (a : HardyIndex m) :
  0 ≤ koszulHomotopyWeight m q a

theorem koszulHomotopyWeight_le {m : ℕ} (hm : 0 < m) (q : ℕ) (a : HardyIndex m) :
  koszulHomotopyWeight m q a ≤ (m : ℝ)

@[simp] theorem koszulHomotopyWeight_zero (m : ℕ) :
  koszulHomotopyWeight m 0 (0 : HardyIndex m) = 0

def hardyHomotopyWeight {m : ℕ} (hm : 0 < m) (q : ℕ) :
  HardySpace m →L[ℂ] HardySpace m

theorem hardyHomotopyWeight_apply {m : ℕ} (hm : 0 < m) (q : ℕ)
    (x : HardySpace m) (a : HardyIndex m) :
  hardyHomotopyWeight hm q x a = (koszulHomotopyWeight m q a : ℂ) * x a

theorem hardyHomotopyWeight_single {m : ℕ} (hm : 0 < m) (q : ℕ)
    (a : HardyIndex m) (z : ℂ) :
  hardyHomotopyWeight hm q (lp.single 2 a z) =
    lp.single 2 a ((koszulHomotopyWeight m q a : ℂ) * z)

theorem hardyHomotopyWeight_norm_le {m : ℕ} (hm : 0 < m) (q : ℕ) :
  ‖hardyHomotopyWeight hm q‖ ≤ (m : ℝ)
```

## Proof dependencies

| Target | Existing input and calculation |
| --- | --- |
| Scalar definition and zero value | `HardyModel.lean` defines `HardyIndex m = Fin m → ℕ` and `degree a = ∑ i, a i`. Simplifying this finite sum at `a = 0` and `div_zero` gives the vacuum value for every `m`. |
| Lower and upper scalar bounds | For `0 < m`, both numerator and denominator are nonnegative. In the case `k+q=0` division gives zero. Otherwise `1 ≤ k+q` since the degrees are natural. Over the reals, `m*(k+q) - (k+m-1) = (m-1)*(k+q-1) + q ≥ 0`. Use `div_le_iff₀` with `0 < k+q`. This single calculation works for every `q : ℕ`. |
| Operator definition | `L2Operators.lean` supplies `weightedDiagonal w C hC hw`. Set `w a = (koszulHomotopyWeight m q a : ℂ)` and `C = (m : ℝ)`. `Complex.norm_real`, `Real.norm_eq_abs`, and `abs_of_nonneg` turn the scalar estimate into `hw`, following `HardyModel.norm_shiftWeight_le`. |
| Apply, single, operator norm | Use `weightedDiagonal_apply`, `weightedDiagonal_single`, and `weightedDiagonal_norm_le` from `L2Operators.lean` on that same operator. `HardySpace m` is by definition `L2 (HardyIndex m)`. |

At `m = 0`, `HardyIndex 0` has its unique element and `degree a = 0`. For `q > 0` the real weight equals `-1 / q`. This accounts for `hm` on both bound theorems and on the operator interface. The scalar definition and the vacuum theorem include `m = 0`. At `m = 1, q = 0, k > 0` the weight equals one. The exterior projections, the homotopy operator on the tensor product, and its identity on the completed complex are separate downstream claims.

After registration, the proposed verification consists of a strict build of this single module and a native `#check @...` and `#print axioms` for the eight names above. The earlier read-only inventory in `K7_REUSE_DRAFT.md` covers 316 Issue comments through `7443935520`. The root coordinator owns the fresh main and Issue readback for registration.
