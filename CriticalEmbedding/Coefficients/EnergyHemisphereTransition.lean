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
theorem hemisphereChange_smooth : ContDiffOn ℝ ∞ (hemisphereChange R a b) (hemisphereOverlap R a b) := by
  have inside : MapsTo (energyHemisphereFamily R a.val) (hemisphereOverlap R a b) (hemispherePositive b.val) :=
    fun _ h => h
  exact (energyProductCoordinates_smooth R b.val).comp (energyHemisphere_smooth R hR a.val).contDiffOn inside

include hR in
theorem hemisphereChange_same {x : EnergyTangentProduct a.val} (hx : x∈hemisphereOverlap R a b) :
    energyHemisphereFamily R b.val (hemisphereChange R a b x)=energyHemisphereFamily R a.val x := by
  let A : EnergySphereProduct (V := Y) R := energyProductHemisphere R hR a x
  let eb := energyProductHemisphere R hR b
  have inside : A∈eb.target := hx
  have back : eb (eb.symm A)=A := eb.right_inv inside
  exact congrArg (fun B : EnergySphereProduct (V := Y) R => B.val) back

include hR in
theorem hemisphereChange_mem {x : EnergyTangentProduct a.val} (hx : x∈hemisphereOverlap R a b) :
    hemisphereChange R a b x∈hemisphereOverlap R b a := by
  change energyHemisphereFamily R b.val (hemisphereChange R a b x)∈hemispherePositive a.val
  let ea := energyProductHemisphere R hR a
  have inside : x∈ea.source := Set.mem_univ x
  have pos : energyHemisphereFamily R a.val x∈hemispherePositive a.val := ea.map_source inside
  exact (hemisphereChange_same R hR a b hx).symm ▸ pos

include hR in
theorem hemisphereChange_inverse {x : EnergyTangentProduct a.val} (hx : x∈hemisphereOverlap R a b) :
    hemisphereChange R b a (hemisphereChange R a b x)=x := by
  let ea := energyProductHemisphere R hR a
  have inside : x∈ea.source := Set.mem_univ x
  calc
    _ = energyProductCoordinates R a.val (energyHemisphereFamily R a.val x) :=
      congrArg (energyProductCoordinates R a.val) (hemisphereChange_same R hR a b hx)
    _ = x := ea.left_inv inside

def polynomialChartChange (p : EnergyTangentProduct a.val × Z) : EnergyTangentProduct b.val × Z :=
  (hemisphereChange R a b p.1,p.2)

def polynomialOverlap : Set (EnergyTangentProduct a.val × Z) := Prod.fst ⁻¹' hemisphereOverlap R a b

include hR in
theorem polynomialOverlap_open : IsOpen (polynomialOverlap (Z := Z) R a b) :=
  (hemisphereOverlap_open R hR a b).preimage continuous_fst

include hR in
theorem polynomialChange_smooth : ContDiffOn ℝ ∞ (polynomialChartChange (Z := Z) R a b) (polynomialOverlap R a b) := by
  let fst : EnergyTangentProduct a.val × Z → EnergyTangentProduct a.val := Prod.fst
  have hf : ContDiff ℝ ∞ fst := contDiff_fst
  have maps : MapsTo fst (polynomialOverlap (Z := Z) R a b) (hemisphereOverlap R a b) := fun _ h => h
  exact ((hemisphereChange_smooth R hR a b).comp hf.contDiffOn maps).prodMk contDiff_snd.contDiffOn

include hR in
theorem polynomialChange_same (p : EnergyTangentProduct a.val × Z) (inDom : p∈polynomialOverlap R a b) :
    (energyHemisphereFamily R b.val (polynomialChartChange R a b p).1,(polynomialChartChange R a b p).2)=
      (energyHemisphereFamily R a.val p.1,p.2) := by
  have hx : p.1∈hemisphereOverlap R a b := inDom
  exact Prod.ext (hemisphereChange_same R hR a b hx) rfl

include hR in
theorem polynomialChange_triangle (p : EnergyTangentProduct a.val × Z) (inDom : p∈polynomialOverlap R a b) :
    polynomialChartChange R b a (polynomialChartChange R a b p)=p := by
  have hx : p.1∈hemisphereOverlap R a b := inDom
  exact Prod.ext (hemisphereChange_inverse R hR a b hx) rfl

include hR in
theorem polynomialChange_derivative_inverse (p : EnergyTangentProduct a.val × Z) (inDom : p∈polynomialOverlap R a b) :
    let t := polynomialChartChange R a b p
    (fderiv ℝ (polynomialChartChange (Z := Z) R b a) t).comp
      (fderiv ℝ (polynomialChartChange (Z := Z) R a b) p)=ContinuousLinearMap.id ℝ _ := by
  intro t
  let forward : EnergyTangentProduct a.val × Z → EnergyTangentProduct b.val × Z := polynomialChartChange R a b
  let back : EnergyTangentProduct b.val × Z → EnergyTangentProduct a.val × Z := polynomialChartChange R b a
  have nbh : polynomialOverlap (Z := Z) R a b ∈ 𝓝 p := (polynomialOverlap_open (Z := Z) R hR a b).mem_nhds inDom
  have ht : t∈polynomialOverlap (Z := Z) R b a := hemisphereChange_mem R hR a b (x := p.1) inDom
  have nbh' : polynomialOverlap (Z := Z) R b a ∈ 𝓝 t := (polynomialOverlap_open (Z := Z) R hR b a).mem_nhds ht
  have dt : HasFDerivAt forward (fderiv ℝ forward p) p :=
    (((polynomialChange_smooth (Z := Z) R hR a b).contDiffAt nbh).differentiableAt (by simp)).hasFDerivAt
  have ds : HasFDerivAt back (fderiv ℝ back t) (forward p) :=
    (((polynomialChange_smooth (Z := Z) R hR b a).contDiffAt nbh').differentiableAt (by simp)).hasFDerivAt
  have same : back ∘ forward =ᶠ[𝓝 p] id := by
    filter_upwards [nbh] with q hq
    exact polynomialChange_triangle R hR a b q hq
  have did : HasFDerivAt (back ∘ forward) (ContinuousLinearMap.id ℝ (EnergyTangentProduct a.val × Z)) p :=
    (hasFDerivAt_id (𝕜 := ℝ) p).congr_of_eventuallyEq same
  exact (ds.comp p dt).unique did

#print axioms hemisphereOverlap
#print axioms hemisphereChange
#print axioms hemisphereOverlap_open
#print axioms hemisphereChange_smooth
#print axioms hemisphereChange_same
#print axioms hemisphereChange_mem
#print axioms hemisphereChange_inverse
#print axioms polynomialChartChange
#print axioms polynomialOverlap
#print axioms polynomialOverlap_open
#print axioms polynomialChange_smooth
#print axioms polynomialChange_same
#print axioms polynomialChange_triangle
#print axioms polynomialChange_derivative_inverse

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

