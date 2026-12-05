# Same-matrix Gaussian realization

Original #6, fixed manuscript 60a95780, TeX1932–1939 and 1956.
`P04/MatrixPhase.lean` constructs an actual continuous real bilinear map
from the selected complex matrix, proves its complex-slot extension is
that same matrix, and proves smooth dependence on that matrix and the
real first derivative. `P04/MarkedGaussianFamily.lean` then directly
consumes the already checked common marked-Hessian neighborhood to
produce one explicit joint-smooth quadratic phase family, its exact
first derivative, its exact Hessian, the same complex interpolation
columns and strictly positive imaginary part off the center.

Neither source is included in frozen batch 3. MatrixPhase must actually
compile before the dependent Gaussian consumer is compiled. These
local coordinate phases still need the same physical opening and chart
attachment; the published Foundations chart Hessian and projection
formulas are reused rather than re-created.
