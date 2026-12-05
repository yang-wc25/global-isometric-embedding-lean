module

public import CriticalEmbedding.NewBatch04.PolynomialKoszul

/-! Algebraic Koszul signatures and exhaustive public axiom queries for K1 and K2. -/

@[expose] public section

namespace CriticalEmbedding.NewBatch04

#check @polynomialKoszulDelta_square
#check @polynomialKoszul_anticommutator_tmul
#check @polynomialKoszul_homotopy_coordinateBlade

#print axioms ExteriorFiber
#print axioms exteriorCoord
#print axioms exteriorCreate
#print axioms exteriorContract
#print axioms exteriorContract_anticommute
#print axioms exteriorContract_square
#print axioms exteriorContract_create
#print axioms exteriorNumber
#print axioms exteriorNumber_apply
#print axioms exteriorNumber_one
#print axioms exteriorNumber_wedge
#print axioms exteriorNumber_blade
#print axioms exteriorNumber_homogeneous
#print axioms coordinateBlade
#print axioms exteriorNumber_coordinateBlade
#print axioms KoszulPolynomial
#print axioms PolynomialKoszulSpace
#print axioms polynomialKoszulDelta
#print axioms polynomialKoszulHomotopy
#print axioms polynomialKoszulDelta_tmul
#print axioms polynomialKoszulHomotopy_tmul
#print axioms polynomialKoszulDelta_square
#print axioms polynomialKoszul_anticommutator_tmul
#print axioms polynomial_euler_monomial
#print axioms polynomialKoszul_homotopy_coordinateBlade

end CriticalEmbedding.NewBatch04
