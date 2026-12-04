import Lean

/-!
Local coefficient checks for the fixed manuscript, lines 800–823 and 2099–2119.
The variable `E` is the coupled term εv and `K` is β. Multiplication is
evaluation of the two tensor factors on nominated tangent vectors. The fourth
difference is unnormalized, so all identities also hold without division by 24.
-/

namespace CriticalEmbedding.Installation.AlgebraAudit

variable {R : Type u} [Lean.Grind.CommRing R]

def measured (B D E K t : R) : R :=
  B + t * D + t ^ 2 * E + t ^ 3 * K

def fourthDifference (f : R → R) : R :=
  f 0 - 4 * f 1 + 6 * f 2 - 4 * f 3 + f 4

/-- Evaluate H4 on an ordered pair of tangent vectors. The two sets of
coefficients may be chosen independently. -/
theorem fourthDifferencePair (Bx Dx Ex Kx By Dy Ey Ky : R) :
    fourthDifference (fun t => measured Bx Dx Ex Kx t * measured By Dy Ey Ky t) =
      24 * (Ex * Ey + Dx * Ky + Kx * Dy +
        10 * (Ex * Ky + Kx * Ey) + 65 * Kx * Ky) := by
  unfold fourthDifference measured
  grind

/-- The diagonal form records both multiplicities of each mixed term. -/
theorem fourthDifferenceSquare (B D E K : R) :
    fourthDifference (fun t => (measured B D E K t) ^ 2) =
      24 * (E ^ 2 + 2 * D * K + 20 * E * K + 65 * K ^ 2) := by
  unfold fourthDifference measured
  grind

/-- Cofactor expansion along the first column (1, 0, 0), for columns
`e², (u - c e)², (a u + b d e)²` in the basis `e², u ⊙ e, u²`. -/
theorem donorDeterminant (a b c d : R) :
    (-2 * c) * a ^ 2 - (2 * a * b * d) * 1 = -2 * a * (a * c + b * d) := by
  grind

/-- Twice the symmetric product at a pair of tangent vectors, with the two
readings of the first covector followed by the two readings of the second. -/
def twiceSym (sx sy tx ty : R) : R :=
  sx * ty + tx * sy

/-- Exact donor and tangent decomposition for a distinct-label pair in H5.
The only factor needed to isolate the mixed tensor is the elected scalar
`a*c + b*d`. No inverse of a material covector is involved. -/
theorem mixedPairPayment (a b c d ux uy vx vy ex ey : R) :
    let q := a * c + b * d
    q * twiceSym ux uy vx vy +
      2 * a * d * (ux - c * ex) * (uy - c * ey) +
      2 * b * c * (vx - d * ex) * (vy - d * ey) -
      2 * c * d * q * ex * ey =
    twiceSym (a * ux + b * vx) (a * uy + b * vy)
      (d * ux + c * vx - 2 * c * d * ex) (d * uy + c * vy - 2 * c * d * ey) := by
  dsimp only [twiceSym]
  grind

end CriticalEmbedding.Installation.AlgebraAudit
