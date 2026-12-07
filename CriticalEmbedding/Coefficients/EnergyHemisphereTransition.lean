import CriticalEmbedding.Coefficients.EnergyProductHemisphere

/-! The change between two genuine product-sphere parameter charts.
Every original column is preserved on their overlap, including while
an independent polynomial parameter varies. -/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open Set Function Filter
open scoped Classical Topology ContDiff

variable {I Y Z : Type*} [Fintype I] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  (R : I → ℝ) (hR : ∀ i,0<R i) (a b : EnergySphereProduct (V := Y) R)

def hemisphereOverlap : Set (EnergyTangentProduct a.val) :=
  energyHemisphereFamily R a.val ⁻¹' hemispherePositive b.val

def hemisphereChange (x : EnergyTangentProduct a.val) : EnergyTangentProduct b.val :=
  energyProductCoordinates R b.val (energyHemisphereFamily R a.val x)

include hR in
theorem hemisphereOverlap_open : IsOpen (hemisphereOverlap R a b) :=
  (isOpen_hemispherePositive b.val).preimage (energyHemisphere_smooth R hR a.val).continuous

include hR in
theorem hemisphereChange_smooth : ContDiffOn ℝ ∞ (hemisphereChange R a b) (hemisphereOverlap R a b) :=
  (energyProductCoordinates_smooth R b.val).comp (energyHemisphere_smooth R hR a.val).contDiffOn (fun _ h => h)

include hR in
theorem hemisphereChange_same {x : EnergyTangentProduct a.val} (hx : x∈hemisphereOverlap R a b) :
    energyHemisphereFamily R b.val (hemisphereChange R a b x)=energyHemisphereFamily R a.val x := by
  let e := energyProductHemisphere R hR a
  let e' := energyProductHemisphere R hR b
  have inside : e x∈e'.target := hx
  exact congrArg Subtype.val (e'.right_inv inside)

include hR in
theorem hemisphereChange_mem {x : EnergyTangentProduct a.val} (hx : x∈hemisphereOverlap R a b) :
    hemisphereChange R a b x∈hemisphereOverlap R b a := by
  change energyHemisphereFamily R b.val (hemisphereChange R a b x)∈hemispherePositive a.val
  rw [hemisphereChange_same R hR a b hx]
  exact (energyProductHemisphere R hR a).map_source (Set.mem_univ x)

include hR in
theorem hemisphereChange_inverse {x : EnergyTangentProduct a.val} (hx : x∈hemisphereOverlap R a b) :
    hemisphereChange R b a (hemisphereChange R a b x)=x := by
  change energyProductCoordinates R a.val (energyHemisphereFamily R b.val (hemisphereChange R a b x))=x
  rw [hemisphereChange_same R hR a b hx]
  exact (energyProductHemisphere R hR a).left_inv (Set.mem_univ x)

def polynomialChartChange (p : EnergyTangentProduct a.val × Z) : EnergyTangentProduct b.val × Z :=
  (hemisphereChange R a b p.1,p.2)

def polynomialOverlap : Set (EnergyTangentProduct a.val × Z) := Prod.fst ⁻¹' hemisphereOverlap R a b

include hR in
theorem polynomialOverlap_open : IsOpen (polynomialOverlap (Z := Z) R a b) :=
  (hemisphereOverlap_open R hR a b).preimage continuous_fst

include hR in
theorem polynomialChange_smooth : ContDiffOn ℝ ∞ (polynomialChartChange (Z := Z) R a b) (polynomialOverlap R a b) :=
  ((hemisphereChange_smooth R hR a b).comp contDiff_fst.contDiffOn (fun _ h => h)).prodMk contDiff_snd.contDiffOn

include hR in
theorem polynomialChange_same (p : EnergyTangentProduct a.val × Z) (inDom : p∈polynomialOverlap R a b) :
    (energyHemisphereFamily R b.val (polynomialChartChange R a b p).1,(polynomialChartChange R a b p).2)=
      (energyHemisphereFamily R a.val p.1,p.2) :=
  Prod.ext (hemisphereChange_same R hR a b inDom) rfl

include hR in
theorem polynomialChange_triangle (p : EnergyTangentProduct a.val × Z) (inDom : p∈polynomialOverlap R a b) :
    polynomialChartChange R b a (polynomialChartChange R a b p)=p :=
  Prod.ext (hemisphereChange_inverse R hR a b inDom) rfl

include hR in
theorem polynomialChange_derivative_inverse (p : EnergyTangentProduct a.val × Z) (inDom : p∈polynomialOverlap R a b) :
    let t := polynomialChartChange R a b p
    (fderiv ℝ (polynomialChartChange (Z := Z) R b a) t).comp
      (fderiv ℝ (polynomialChartChange (Z := Z) R a b) p)=ContinuousLinearMap.id ℝ _ := by
  intro t
  have dt := (polynomialChange_smooth (Z := Z) R hR a b).contDiffAt ((polynomialOverlap_open R hR a b).mem_nhds inDom)
  have ht : t∈polynomialOverlap R b a := hemisphereChange_mem R hR a b inDom
  have ds := (polynomialChange_smooth (Z := Z) R hR b a).contDiffAt ((polynomialOverlap_open R hR b a).mem_nhds ht)
  have comp := (ds.differentiableAt (by simp)).hasFDerivAt.comp p (dt.differentiableAt (by simp)).hasFDerivAt
  have same : polynomialChartChange (Z := Z) R b a ∘ polynomialChartChange R a b =ᶠ[𝓝 p] id :=
    ((polynomialOverlap_open R hR a b).mem_nhds inDom).mono fun v hv => polynomialChange_triangle R hR a b v hv
  exact comp.unique ((hasFDerivAt_id p).congr_of_eventuallyEq same)

#print axioms hemisphereChange_same
#print axioms polynomialChange_derivative_inverse

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
