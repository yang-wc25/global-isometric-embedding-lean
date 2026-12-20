import CriticalEmbedding.Coefficients.NativeMovingTaylorCore
import CriticalEmbedding.Coefficients.PhysicalHermiteWhitening
import CriticalEmbedding.Coefficients.PhysicalHermitePrimitive
import CriticalEmbedding.Correction.Phase1.OccupationDivisionChecks
import CriticalEmbedding.Correction.Phase1.HermiteTensorSpan
import CriticalEmbedding.Endpoint.PhysicalHermiteTransport
import CriticalEmbedding.Endpoint.RegisteredReturnCovectors
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix MeasureTheory Module Metric GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal ENNReal Matrix.Norms.Elementwise

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.GaussianPrimary
  _root_.CriticalEmbedding.Convergence _root_.CriticalEmbedding.Convergence.Smoothing
  _root_.CriticalEmbedding.Correction.Phase1
  GlobalEmbedding.Offline GlobalEmbedding.Upgrade _root_.CriticalEmbedding.Installation
  _root_.CriticalEmbedding.Installation.NativeAccelerationJets
  _root_.CriticalEmbedding.Installation.DonorGramJets
  _root_.CriticalEmbedding.NewBatch01 _root_.CriticalEmbedding.NewBatch06
  _root_.CriticalEmbedding.NewBatch09
  _root_.CriticalEmbedding.SignedPencils.P04
open scoped NativeRadialOperators

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Target" => CriticalEmbedding.E (criticalDim n)

open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.Correction.Phase1
  CriticalEmbedding.Endpoint.PrimaryGaussianTransport in
open scoped ComplexOrder in
/-- The original Hermite multiplier and its two missing rows at one
actual sampled direction. The occupation estimate includes both signs
of the harmonic. The Cartesian two-row solution uses positive
multiplicity and preserves its stated finite polynomial degree. -/
theorem MaterialHaarRoom.pure_draw_transport
    {qFrame : ℕ} {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
    {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
    {body:Host→∀k,Set (NativeMarkSource 96 k)}
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
    {N₁:NormalMeanChart Vg qFrame F₁ e₁ σ₁} {y:Model}
    (P:MaterialHaarRoom law body N₁ y) (j:Fin P.count) (z:Model) (hz:z∈P.window)
    (t:body (P.sheet j) (P.arity j)) {ε₀:ℝ} (positive:0<ε₀)
    (selected:Endpoint.SpectralSeparated (P.fieldRatio j z t) ε₀) :
    let field:=P.original j
    let point:=(z,field.offset z+P.samplingRadius • t.val)
    let pair:=nativePhysicalPair N₁.stress (N₁.metric z) P.basis (N₁.row z) (fderiv ℝ N₁.row z)
      (field.frequency point) (field.angular.right point) (field.angular.left point)
    let U:=sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian point)) pair.1
    let plus:=spectralPlus (gramCross U) (gramDet U)
    let minus:=spectralMinus (gramCross U) (gramDet U)
    minus<0 ∧ (∀a b:ℕ,|minus| *ε₀/((a:ℝ)+1)^2≤|((a:ℝ)+1)*plus+((b:ℝ)+1)*minus|) ∧
    (∀k:ℤ,k≠0→∀(index:Type) (p q height:index→ℕ), (∀i,p i≤height i) →
      ∀(f:index→ℂ) (weight:index→ℝ),
        let value:=fun i=>occupationCurlMultiplier k plus minus (p i) (q i)
        let solved:=occupationDivision value f
        (∀i,value i*solved i=f i) ∧
          (Summable (fun i=>weight i^2*(((height i:ℝ)+1)^2*‖f i‖)^2) →
           Summable (fun i=>weight i^2*‖solved i‖^2) ∧
           (∑'i,weight i^2*‖solved i‖^2)≤(|(k:ℝ)| *(|minus| *ε₀))⁻¹^2*
             ∑'i,weight i^2*(((height i:ℝ)+1)^2*‖f i‖)^2)) ∧
    ∀(d:ℕ) (k:ℝ),0<k→∀f g:MvPolynomial (Fin n) ℂ,f.totalDegree≤d+1 → g.totalDegree≤d+1→
      let sol:=Endpoint.PrimaryGaussianTransport.transportPair d k U f g
      sol.2.totalDegree≤d ∧ sol.1.totalDegree≤d+2 ∧
        gaussianPolynomialDerivative k (U.col 0) sol.1-gaussianPolynomialAdjoint k (U.col 0) sol.2=f ∧
        gaussianPolynomialDerivative k (U.col 1) sol.1-gaussianPolynomialAdjoint k (U.col 1) sol.2=g := by
  intro field point pair U plus minus
  have data:=field.angular.physical point (field.inside z hz t)
  have gram:twoColumnGram U=phaseRowGram pair.1 pair.2:=
    sqrtWeightedColumns_gram_eq_phaseRowGram (field.angular.hessian point) pair.1 pair.2
      data.2.2.1 data.2.2.2.1 data.2.2.2.2.1.posSemidef
  have definite:(twoColumnGram U).PosDef:=gram.symm ▸ data.2.2.2.2.2.2.1
  have neg:minus<0:=spectralMinus_neg (gramDet_pos_of_posDef U definite)
  have rate:P.fieldRatio j z t=plus/|minus|:=rfl
  have floor:=shiftedCurlFloor_of_diophantine positive neg rate selected
  refine ⟨neg,floor.1,?_,?_⟩
  · intro k hk index p q height upper f weight value solved
    have hk':(k:ℝ)≠0:=by exact_mod_cast hk
    refine ⟨fun i=>(occupationDivision_spec hk' positive neg rate selected p q height upper f i).1,?_⟩
    intro finite
    exact occupationDivision_weighted_square_sum hk' positive neg rate selected p q height upper f weight finite
  · intro d k hk f g hf hg
    exact Endpoint.PrimaryGaussianTransport.transportPair_spec d k hk U definite
      (fun a _ b _=>abs_pos.mp (floor.2 a b)) f g hf hg


section PhysicalHermiteCurl

open MeasureTheory MvPolynomial CriticalEmbedding.Correction.Phase1
  CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
  CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open scoped Matrix ComplexConjugate ComplexOrder

/-- The separated ratio of the actual mark pays the original polynomial inverse in
physical L², uniformly through the finite degree. Both the inverse and its right-hand
side use the same unrotated Cartesian synthesis. -/
theorem MaterialHaarRoom.pure_draw_curl_l2
    {qFrame : ℕ} {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
    {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
    {body:Host→∀k,Set (NativeMarkSource 96 k)}
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
    {N₁:NormalMeanChart Vg qFrame F₁ e₁ σ₁} {y:Model}
    (P:MaterialHaarRoom law body N₁ y) (j:Fin P.count) (z:Model) (hz:z∈P.window)
    (t:body (P.sheet j) (P.arity j)) {ε₀:ℝ} (positive:0<ε₀)
    (selected:Endpoint.SpectralSeparated (P.fieldRatio j z t) ε₀) :
    let field:=P.original j
    let point:=(z,field.offset z+P.samplingRadius • t.val)
    let pair:=nativePhysicalPair N₁.stress (N₁.metric z) P.basis (N₁.row z) (fderiv ℝ N₁.row z)
      (field.frequency point) (field.angular.right point) (field.angular.left point)
    let U:=sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian point)) pair.1
    let minus:=spectralMinus (gramCross U) (gramDet U)
    let Z:=Real.sqrt ((Real.sqrt (2*Real.pi))^n)
    ∃ S : MvPolynomial (Fin n) ℂ →ₗ[ℂ] Lp ℂ 2 (volume : Measure Model),
      (∀ p, (S p : Model→ℂ) =ᵐ[volume] fun x ↦
        ((Z⁻¹:ℝ):ℂ)*MvPolynomial.eval (fun i ↦ (x i:ℂ)) p*(Real.exp (-‖x‖^2/4):ℂ)) ∧
      ∀ D₀ : ℕ, ∀ m₀ : ℝ, 0<m₀ → ∀ f : MvPolynomial (Fin n) ℂ, f.totalDegree≤D₀ →
        let solution:=originalCurlInverse D₀ m₀ U f
        physicalRowCurl m₀ U solution=f ∧
          ‖S solution‖ ≤ (((D₀+n:ℕ):ℝ)+1)^2 / (m₀*(|minus| *ε₀))*‖S f‖ := by
  classical
  intro field point pair U minus Z
  obtain ⟨S,original,cost⟩:=physical_hermite_original_curl_gap (n:=n)
  refine ⟨S,original,?_⟩
  have data:=field.angular.physical point (field.inside z hz t)
  have gram : twoColumnGram U=phaseRowGram pair.1 pair.2 :=
    sqrtWeightedColumns_gram_eq_phaseRowGram (field.angular.hessian point) pair.1 pair.2
      data.2.2.1 data.2.2.2.1 data.2.2.2.2.1.posSemidef
  have definite : (twoColumnGram U).PosDef := gram.symm ▸ data.2.2.2.2.2.2.1
  have measured:=P.pure_draw_transport j z hz t positive selected
  have strict : 0 < |minus| * ε₀ := mul_pos (abs_pos.mpr measured.1.ne) positive
  intro D₀ m₀ hm f hf solution
  let H:=(((D₀+n:ℕ):ℝ)+1)^2
  have hH:0<H:=by dsimp [H]; positivity
  let gap:=|minus| *ε₀/H
  have gapPos:0<gap:=div_pos strict hH
  have reserve (i) (hi:i≤D₀+n) (l) (_:l≤D₀+n) :
      gap≤|((i:ℝ)+1)*spectralPlus (gramCross U) (gramDet U)+((l:ℝ)+1)*minus| := by
    have base: (i:ℝ)+1 ≤ ((D₀+n:ℕ):ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hi 1
    have denom : ((i:ℝ)+1)^2≤H := pow_le_pow_left₀ (by positivity) base 2
    exact (div_le_div_of_nonneg_left strict.le (by positivity) denom).trans (measured.2.1 i l)
  have paid:=cost D₀ m₀ hm U definite gap gapPos reserve f ((mem_restrictTotalDegree _ _ _).mpr hf)
  have exactSolution:=originalCurlInverse_spec D₀ m₀ hm U definite
    (fun i hi l hl ↦ abs_pos.mp (gapPos.trans_le (reserve i (by simpa using hi) l (by simpa using hl))))
    f ((mem_restrictTotalDegree _ _ _).mpr hf)
  refine ⟨exactSolution.2,?_⟩
  have divBound := (le_div_iff₀ (mul_pos hm gapPos)).mpr ((mul_comm _ _).trans_le paid)
  calc
    ‖S solution‖ ≤ ‖S f‖/(m₀*gap) := divBound
    _=H/(m₀*(|minus| *ε₀))*‖S f‖ := by dsimp only [gap]; field_simp [hm.ne',strict.ne',hH.ne'] <;> ring

end PhysicalHermiteCurl

#print axioms MaterialHaarRoom.pure_draw_curl_l2



section PhysicalHermiteSeminorm

open MeasureTheory MvPolynomial CriticalEmbedding.Correction.Phase1 LineDeriv
  CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped LineDeriv

/-- The same unrotated finite curl inverses reconstruct an actual Schwartz
solution of the two-row curl for every Schwartz forcing. -/
theorem MaterialHaarRoom.pure_draw_schwartz_curl
    {qFrame : ℕ} {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
    {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
    {body:Host→∀k,Set (NativeMarkSource 96 k)}
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
    {N₁:NormalMeanChart Vg qFrame F₁ e₁ σ₁} {y:Model}
    (P:MaterialHaarRoom law body N₁ y) (j:Fin P.count) (z:Model) (hz:z∈P.window)
    (t:body (P.sheet j) (P.arity j)) {ε₀:ℝ} (positive:0<ε₀)
    (selected:Endpoint.SpectralSeparated (P.fieldRatio j z t) ε₀) :
    let field:=P.original j
    let point:=(z,field.offset z+P.samplingRadius • t.val)
    let pair:=nativePhysicalPair N₁.stress (N₁.metric z) P.basis (N₁.row z) (fderiv ℝ N₁.row z)
      (field.frequency point) (field.angular.right point) (field.angular.left point)
    let U:=sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian point)) pair.1
    let Z:=Real.sqrt ((Real.sqrt (2*Real.pi))^n)
    ∃ B:HilbertBasis (Fin n→ℕ) ℂ (Lp ℂ 2 (volume:Measure Model)),
      ∀m:ℝ,0<m→∀f:SchwartzMap Model ℂ,
        let coef:=fun a:Fin n→ℕ↦((Z⁻¹:ℝ):ℂ)*B.repr (f.toLp 2 volume) a
        let piece:=fun a:Fin n→ℕ↦coef a • physicalGaussianMode
          (originalCurlInverse (∑i,a i) m U (tensorHermiteMode a))
        ∃u:SchwartzMap Model ℂ,HasSum piece u ∧ physicalSchwartzRowCurl m U u=f ∧
          ∀k l:ℕ,Summable (fun a↦SchwartzMap.seminorm ℂ k l (piece a)) ∧
            SchwartzMap.seminorm ℂ k l u≤∑'a,SchwartzMap.seminorm ℂ k l (piece a) := by
  classical
  intro field point pair U Z
  let Z₀:ℂ:=((Z⁻¹:ℝ):ℂ)
  let minus:=spectralMinus (gramCross U) (gramDet U)
  obtain ⟨B,original,weighted⟩:=physical_schwartz_hermite_weighted_squares (n:=n)
  obtain ⟨S,physical,solve⟩:=P.pure_draw_curl_l2 j z hz t positive selected
  have same (a:Fin n→ℕ):S (tensorHermiteMode a)=B a :=
    Lp.ext ((physical (tensorHermiteMode a)).trans (original a).symm)
  refine ⟨B,?_⟩
  intro m hm f coef piece
  have tcost:0<m*(|minus| *ε₀):=mul_pos hm (mul_pos (abs_pos.mpr (P.pure_draw_transport j z hz t positive selected).1.ne) positive)
  have rapid (Q:ℕ):Summable (fun a:Fin n→ℕ↦‖B.repr (f.toLp 2 volume) a‖*physicalOccupationHeight a^Q) :=
    physical_source_weighted_l1 B f (fun l↦by obtain ⟨g,h,_⟩:=weighted f l;exact ⟨g,h⟩) Q
  have grad (a:Fin n→ℕ):tensorHermiteMode a∈restrictTotalDegree (Fin n) ℂ (∑i,a i) := by
    rw [←tensorHermiteMode_span_totalDegree]
    exact Submodule.subset_span ⟨a, show ∑ i, a i ≤ ∑ i, a i from le_rfl, rfl⟩
  let inverse:=fun a:Fin n→ℕ↦originalCurlInverse (∑i,a i) m U (tensorHermiteMode a)
  have degree (a:Fin n→ℕ):inverse a∈restrictTotalDegree (Fin n) ℂ (∑i,a i) :=
    inverseAtPoles_preserves _ _ (physicalRowCurl_cut m hm.le U _) _ (grad a)
  have solved (a:Fin n→ℕ):physicalRowCurl m U (inverse a)=tensorHermiteMode a ∧
      ‖S (inverse a)‖≤(n+1:ℝ)^2/(m*(|minus| *ε₀))*physicalOccupationHeight a^2 := by
    obtain ⟨eq,cost⟩:=solve (∑i,a i) m hm (tensorHermiteMode a) ((mem_restrictTotalDegree _ _ _).mp (grad a))
    refine ⟨eq,?_⟩
    rw [same,B.orthonormal.norm_eq_one,mul_one] at cost
    have den:(((∑i,a i)+n:ℕ):ℝ)+1≤((n:ℝ)+1)*physicalOccupationHeight a := by
      dsimp [physicalOccupationHeight];push_cast
      have hs : (0 : ℝ) ≤ ∑ i : Fin n, (a i : ℝ) := Finset.sum_nonneg (fun i _ => Nat.cast_nonneg (a i))
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hs]
    calc
      _≤_:=cost
      _≤(((n:ℝ)+1)*physicalOccupationHeight a)^2/(m*(|minus| *ε₀)):=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) den 2) tcost.le
      _=_:=by rw [mul_pow];ring
  have paid (k l:ℕ):Summable (fun a↦SchwartzMap.seminorm ℂ k l (piece a)) := by
    let Q:=n+(n+k+l)
    obtain ⟨R,hr,sem⟩:=physical_cut_seminorm_price B S same k l
    let fee:=‖Z₀‖*R*((n+1:ℝ)^2/(m*(|minus| *ε₀)))
    apply ((rapid (Q+2)).mul_left fee).of_nonneg_of_le (fun _↦apply_nonneg _ _)
    intro a
    change _≤fee*(‖B.repr (f.toLp 2 volume) a‖*physicalOccupationHeight a^(Q+2))
    have pr:=sem _ _ (degree a)
    change SchwartzMap.seminorm ℂ k l (coef a • physicalGaussianMode (inverse a))≤_
    rw [map_smul_eq_mul]
    have orig:‖coef a‖=‖Z₀‖*‖B.repr (f.toLp 2 volume) a‖:=norm_mul _ _
    have height:(((∑i,a i:ℕ):ℝ)+1)=physicalOccupationHeight a:=by simp [physicalOccupationHeight,add_comm]
    rw [height] at pr
    calc
      _≤‖coef a‖*((R*physicalOccupationHeight a^Q)*(((n+1:ℝ)^2/(m*(|minus| *ε₀)))*physicalOccupationHeight a^2)):=
        mul_le_mul_of_nonneg_left (pr.trans (mul_le_mul_of_nonneg_left (solved a).2
          (mul_nonneg hr (pow_nonneg (zero_le_one.trans (physicalOccupationHeight_one a)) _)))) (norm_nonneg _)
      _=_:=by rw [orig,pow_add];dsimp [fee];ring
  obtain ⟨u,has,sem⟩:=physical_schwartz_hasSum piece paid
  refine ⟨u,has,?_,fun k l↦⟨paid k l,sem k l⟩⟩
  let project:=SchwartzMap.toLpCLM ℂ ℂ 2 (volume:Measure Model)
  have basis (a:Fin n→ℕ):project (Z₀ • physicalCartesianMode a)=B a := by
    apply Lp.ext
    filter_upwards [(Z₀ • physicalCartesianMode a).coeFn_toLp 2 volume,original a] with x hx h
    change ((Z₀ • physicalCartesianMode a).toLp 2 volume : Model → ℂ) x = (B a : Model → ℂ) x
    rw [hx,h]
    simp [Z₀,Z,physicalCartesianMode,physicalGaussianMode_apply,physicalPolynomialValue,mul_assoc]
  have each (a:Fin n→ℕ) : project (physicalSchwartzRowCurl m U (piece a))=
      B.repr (f.toLp 2 volume) a • B a := by
    change project (physicalSchwartzRowCurl m U (coef a • physicalGaussianMode (inverse a)))=_
    rw [map_smul,physicalSchwartzRowCurl_mode,(solved a).1]
    rw [←basis a]
    simp only [map_smul,smul_smul]
    dsimp only [coef,Z₀];rw [mul_comm]
  have passed:=((has.mapL (physicalSchwartzRowCurl m U)).mapL project)
  simp only [each] at passed
  exact SchwartzMap.injective_toLp 2 volume (passed.unique (B.hasSum_repr (f.toLp 2 volume)))
end PhysicalHermiteSeminorm

#print axioms MaterialHaarRoom.pure_draw_schwartz_curl

section PhysicalHermitePrimitive

open MeasureTheory MvPolynomial CriticalEmbedding.Correction.Phase1
  CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
  CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open scoped Matrix ComplexConjugate ComplexOrder


/-- For the actual selected positive-frequency mark, both forced rows hold as equalities
of physical Schwartz fields, with the same chirp-free Cartesian coordinates throughout. -/
theorem MaterialHaarRoom.pure_draw_schwartz_pair
    {qFrame : ℕ} {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
    {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
    {body:Host→∀k,Set (NativeMarkSource 96 k)}
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
    {N₁:NormalMeanChart Vg qFrame F₁ e₁ σ₁} {y:Model}
    (P:MaterialHaarRoom law body N₁ y) (j:Fin P.count) (z:Model) (hz:z∈P.window)
    (t:body (P.sheet j) (P.arity j)) {ε₀:ℝ} (positive:0<ε₀)
    (selected:Endpoint.SpectralSeparated (P.fieldRatio j z t) ε₀) (m:ℝ) (hm:0<m)
    (g:Fin 2→SchwartzMap Model ℂ) :
    let field:=P.original j
    let point:=(z,field.offset z+P.samplingRadius • t.val)
    let pair:=nativePhysicalPair N₁.stress (N₁.metric z) P.basis (N₁.row z) (fderiv ℝ N₁.row z)
      (field.frequency point) (field.angular.right point) (field.angular.left point)
    let U:=sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian point)) pair.1
    ∃X Y:SchwartzMap Model ℂ,(∀i,physicalSchwartzRow m (U.col i) false X-
      physicalSchwartzRow m (U.col i) true Y=g i) ∧
      ∃piece:ℕ→SchwartzMap Model ℂ,HasSum piece X ∧ ∀k l:ℕ,
        Summable (fun d↦SchwartzMap.seminorm ℂ k l (piece d)) ∧
        SchwartzMap.seminorm ℂ k l X≤∑'d,SchwartzMap.seminorm ℂ k l (piece d) := by
  classical
  intro field point pair U
  let d:=fun i:Fin 2↦physicalSchwartzRow m (U.col i) false
  let a:=fun i:Fin 2↦physicalSchwartzRow m (U.col i) true
  obtain ⟨B,solve⟩:=P.pure_draw_schwartz_curl j z hz t positive selected
  obtain ⟨Y,_,eqn,_⟩:=solve m hm (d 0 (g 1)-d 1 (g 0))
  change d 1 (a 0 Y)-d 0 (a 1 Y)=d 0 (g 1)-d 1 (g 0) at eqn
  let h:=fun i:Fin 2↦g i+a i Y
  have closed:d 0 (h 1)=d 1 (h 0) := by
    dsimp only [h];rw [map_add,map_add]
    exact (sub_eq_sub_iff_add_eq_add.mp eqn).symm.trans (add_comm _ _)
  have data:=field.angular.physical point (field.inside z hz t)
  have gram:twoColumnGram U=phaseRowGram pair.1 pair.2:=
    sqrtWeightedColumns_gram_eq_phaseRowGram (field.angular.hessian point) pair.1 pair.2
      data.2.2.1 data.2.2.2.1 data.2.2.2.2.1.posSemidef
  have definite:(twoColumnGram U).PosDef:=gram.symm ▸ data.2.2.2.2.2.2.1
  obtain ⟨X,rows,rest⟩:=physical_schwartz_closed_row_primitive m hm U definite h closed
  exact ⟨X,Y,fun i↦by rw [rows i];exact add_sub_cancel_right _ _,rest⟩

end PhysicalHermitePrimitive

#print axioms MaterialHaarRoom.pure_draw_schwartz_pair

section ActualHermiteWhitening

open Matrix CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open scoped MatrixOrder ComplexOrder RealInnerProductSpace


/-- The selected room supplies the genuine whitening and the normalized physical
two-row inverse from its original Gaussian floor, upper bound, and actual angular draw. -/
theorem MaterialHaarRoom.pure_draw_whitened_pair
    {qFrame : ℕ} {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
    {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
    {body:Host→∀k,Set (NativeMarkSource 96 k)}
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
    {N₁:NormalMeanChart Vg qFrame F₁ e₁ σ₁} {y:Model}
    (P:MaterialHaarRoom law body N₁ y) (j:Fin P.count) (z:Model) (hz:z∈P.window)
    (t:body (P.sheet j) (P.arity j)) {ε₀:ℝ} (positive:0<ε₀)
    (selected:Endpoint.SpectralSeparated (P.fieldRatio j z t) ε₀) (m:ℝ) (hm:0<m)
    {floor cap:ℝ} (lower:0<floor) (upper:0≤cap)
    (paid:P.PolynomialGaussianBounds P.samplingRadius floor cap)
    (g:Fin 2→SchwartzMap Model ℂ) :
    let field:=P.original j
    let pt:=(z,field.offset z+P.samplingRadius • t.val)
    let mark:=P.sheetPolynomial j 1 pt 0
    let raw:=field.angular.hessian pt
    let pair:=nativePhysicalPair N₁.stress (N₁.metric z) P.basis (N₁.row z) (fderiv ℝ N₁.row z)
      (field.frequency pt) (field.angular.right pt) (field.angular.left pt)
    let U:=sqrtWeightedColumns (phaseImaginaryWeight raw) pair.1
    ∃e:Model≃L[ℝ]Model,
      U=(CFC.sqrt (raw.map Complex.im)).map Complex.ofRealHom*pair.1 ∧
      (∀x,e x=Real.sqrt (2*m) • Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (CFC.sqrt (raw.map Complex.im)) x) ∧
      (∀x,‖e x‖^2=(2*m)*mark.damping x x) ∧
      ‖e.toContinuousLinearMap‖≤Real.sqrt (2*m*cap) ∧
      ‖e.symm.toContinuousLinearMap‖≤(Real.sqrt (2*m*floor))⁻¹ ∧
      let J:=|LinearMap.det e.toLinearEquiv.toLinearMap|
      let transport:=physicalSchwartzTransport m 0 mark.chirp e (0:Model)
      let inverse:=physicalSchwartzUntransport m 0 mark.chirp e (0:Model)
      ∃X Y:SchwartzMap Model ℂ,
        (∀i,transport (physicalSchwartzRow m (U.col i) false (inverse X)-
               physicalSchwartzRow m (U.col i) true (inverse Y))=g i) ∧
        (∀f:SchwartzMap Model ℂ,(∫x:Model,‖(Real.sqrt J:ℂ)*transport f x‖^2)=∫x:Model,‖f x‖^2) := by
  intro field pt mark raw pair U
  have data:=field.angular.physical pt (field.inside z hz t)
  obtain ⟨e,read,energy,columns,_⟩:=physical_packet_whitening raw data.2.2.1 data.2.2.2.2.1 m hm
  have energy' (x:Model):‖e x‖^2=(2*m)*mark.damping x x := by
    simpa only [mark,MaterialHaarRoom.sheetPolynomial,one_smul,field,raw,pt] using energy x
  have material:=paid z hz j P.samplingRadius ⟨P.radius_pos.le,le_rfl⟩ t 0
  have capQ:‖mark.damping‖≤cap := by
    apply le_trans _ material.2
    exact (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨fwd,bwd⟩:=physical_whitening_norms mark.damping e m floor cap hm lower upper energy' material.1 capQ
  refine ⟨e,columns pair.1,read,energy',fwd,bwd,?_⟩
  intro J transport inverse
  obtain ⟨X,Y,solve,_⟩:=P.pure_draw_schwartz_pair j z hz t positive selected m hm (fun i↦inverse (g i))
  refine ⟨transport X,transport Y,?_,?_⟩
  · intro i
    dsimp only [transport,inverse]
    rw [physicalSchwartzUntransport_transport,physicalSchwartzUntransport_transport]
    rw [solve i]
    exact physicalSchwartzTransport_untransport _ _ _ _ _ _
  · intro f
    have equality (x:Model):‖(Real.sqrt J:ℂ)*transport f x‖=‖(Real.sqrt J:ℂ)*f (e x)‖ := by
      simp only [transport,physicalSchwartzTransport_apply,sub_zero,norm_mul,physicalSchwartzChirp_norm,one_mul]
    simp_rw [equality]
    exact (physical_whitening_energy e f).2

end ActualHermiteWhitening

#print axioms MaterialHaarRoom.pure_draw_whitened_pair

section ActualPureQuarticSource

open CriticalEmbedding.Convergence CriticalEmbedding.Endpoint CriticalEmbedding.NewBatch09
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open Manifold IsManifold

variable {Letter:Type*} [DecidableEq Letter]
local notation "Wordₛ" => Letter →₀ ℤ

private theorem pure_slot_velocity_regular {W:QuarticWeight n M} (carrier:WeightCarrierTable W)
    (chart:OpenPartialHomeomorph M Model) (he:chart∈maximalAtlas IM ∞ M)
    {O:Set Model} (opened:IsOpen O) (inside:O⊆chart.target)
    (imag:∀i,ContMDiff IM 𝓘(ℝ,Target) ∞ (W.imagField i))
    (phase:∀i,ContDiffOn ℝ ∞ (carrier.phase i) O) (s:Option (Fin W.count)) (u:Model) :
    ContDiffOn ℝ ∞ (fun z↦realVelocityCoefficients carrier chart z u s) O := by
  have velocity (f:M→Target) (hf:ContMDiff IM 𝓘(ℝ,Target) ∞ f) :
      ContDiffOn ℝ ∞ (fun z↦weightChartVelocity chart f z u) O := by
    have repr:=((hf.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).mono inside
    apply ((repr.fderiv_of_isOpen opened (m:=∞) (by simp)).clm_apply (g:=fun _:Model↦u) contDiffOn_const).congr
    intro z hz
    exact (fderiv_chart_repr_apply f chart he (inside hz) (hf.contMDiffAt.mdifferentiableAt (by simp)) u).symm
  have rf:ContMDiff IM 𝓘(ℝ,Target) ∞ (weightRealSlot W s) := by
    cases s with | none => exact W.meanSmooth | some i => exact W.realSmooth i
  have ifld:ContMDiff IM 𝓘(ℝ,Target) ∞ (weightImagSlot W s) := by
    cases s with | none => exact contMDiff_const | some i => exact imag i
  have cf:ContDiffOn ℝ ∞ (weightPhaseSlot carrier.phase s) O := by
    cases s with | none => exact contDiffOn_const | some i => exact phase i
  have inv:=cf.inv (fun z _↦carrier.slot_ne_zero s z)
  let a:=fun z↦(weightPhaseSlot carrier.phase s z)⁻¹
  have re:=Complex.reCLM.contDiff.comp_contDiffOn inv
  have im:=Complex.imCLM.contDiff.comp_contDiffOn inv
  let vr:=fun z↦weightChartVelocity chart (weightRealSlot W s) z u
  let vi:=fun z↦weightChartVelocity chart (weightImagSlot W s) z u
  have hr:=velocity _ rf
  have hi:=velocity _ ifld
  have eq (z:Model):realVelocityCoefficients carrier chart z u s =
      ((a z).re • vr z-(a z).im • vi z,(-(a z).im) • vr z-(a z).re • vi z):=by
    rw [←fullIntegerVelocityOperators_apply carrier chart z u s]
    rfl
  simp_rw [eq]
  exact ((re.smul hr).sub (im.smul hi)).prodMk ((im.neg.smul hr).sub (re.smul hi))

private theorem pure_gram_binary_regular {A B:QuarticWeight n M}
    {pa:WeightCarrierTable A} {pb:WeightCarrierTable B}
    (ka:LiftedWeightCarriers pa Wordₛ) (kb:LiftedWeightCarriers pb Wordₛ)
    (chart:OpenPartialHomeomorph M Model) (he:chart∈maximalAtlas IM ∞ M)
    {O:Set Model} (opened:IsOpen O) (inside:O⊆chart.target)
    (ia:∀i,ContMDiff IM 𝓘(ℝ,Target) ∞ (A.imagField i))
    (ib:∀i,ContMDiff IM 𝓘(ℝ,Target) ∞ (B.imagField i))
    (sa:∀i,ContDiffOn ℝ ∞ (pa.phase i) O) (sb:∀i,ContDiffOn ℝ ∞ (pb.phase i) O)
    (w:Wordₛ) :
    ContDiffOn ℝ ∞ (fun z↦integerGramBinary ka kb chart z w) O := by
  classical
  have left (u:Model) (a:Option (Fin A.count)⊕Option (Fin B.count)):
      ContDiffOn ℝ ∞ (fun z↦jointLeftVelocity (B:=B) pa chart z u a) O := by
    cases a with
    | inl a => exact pure_slot_velocity_regular pa chart he opened inside ia sa a u
    | inr a => exact contDiffOn_const
  have right (u:Model) (a:Option (Fin A.count)⊕Option (Fin B.count)):
      ContDiffOn ℝ ∞ (fun z↦jointRightVelocity (A:=A) pb chart z u a) O := by
    cases a with
    | inl a => exact contDiffOn_const
    | inr a => exact pure_slot_velocity_regular pb chart he opened inside ib sb a u
  let b:=nativeSlotBasis n
  have both (u v:Model) :
      ContDiffOn ℝ ∞ (fun z↦(physicalGramCoefficients ka kb chart z u v).1 w) O ∧
      ContDiffOn ℝ ∞ (fun z↦(physicalGramCoefficients ka kb chart z u v).2 w) O := by
    constructor <;>
      simp only [physicalGramCoefficients,trigGramCoefficients,Prod.fst_sum,Prod.snd_sum,
        Finsupp.finsetSum_apply,Finsupp.add_apply,Finsupp.single_apply] <;>
      apply ContDiffOn.sum (s:=Finset.univ) <;> intro i _ <;>
      apply ContDiffOn.sum (s:=Finset.univ) <;> intro j _ <;>
      have li := (left u i).fst <;> have lj := (left u i).snd <;>
      have ri := (right v j).fst <;> have rj := (right v j).snd <;>
      have h11 := li.inner ℝ ri <;> have h22 := lj.inner ℝ rj <;>
      have h21 := lj.inner ℝ ri <;> have h12 := li.inner ℝ rj <;>
      by_cases hd:jointVelocityLabels ka kb i-jointVelocityLabels ka kb j=w <;>
      by_cases hs:jointVelocityLabels ka kb i+jointVelocityLabels ka kb j=w <;>
      simp only [hd,hs,ite_false,ite_true] <;> fun_prop
  let re:=fun z (ij:Fin n×Fin n)↦(physicalGramCoefficients ka kb chart z (b ij.1) (b ij.2)).1 w
  let im:=fun z (ij:Fin n×Fin n)↦(physicalGramCoefficients ka kb chart z (b ij.1) (b ij.2)).2 w
  apply ((materialSlotForm_smooth re (fun i j↦(both (b i) (b j)).1)).prodMk
    (materialSlotForm_smooth im (fun i j↦(both (b i) (b j)).2))).congr
  intro z _
  apply Prod.ext <;> apply chartForm_eq_of_slots <;> intro i j <;> rw [materialSlotForm_read]
  · exact (integerGramBinary_apply ka kb chart z (b i) (b j) w).1
  · exact (integerGramBinary_apply ka kb chart z (b i) (b j) w).2

theorem pure_quartic_binary_regular {A B C:QuarticWeight n M}
    {pa:WeightCarrierTable A} {pb:WeightCarrierTable B} {pc:WeightCarrierTable C}
    (ka:LiftedWeightCarriers pa Wordₛ) (kb:LiftedWeightCarriers pb Wordₛ) (kc:LiftedWeightCarriers pc Wordₛ)
    (chart:OpenPartialHomeomorph M Model) (he:chart∈maximalAtlas IM ∞ M)
    {O:Set Model} (opened:IsOpen O) (inside:O⊆chart.target)
    (ia:∀i,ContMDiff IM 𝓘(ℝ,Target) ∞ (A.imagField i))
    (ib:∀i,ContMDiff IM 𝓘(ℝ,Target) ∞ (B.imagField i))
    (ic:∀i,ContMDiff IM 𝓘(ℝ,Target) ∞ (C.imagField i))
    (sa:∀i,ContDiffOn ℝ ∞ (pa.phase i) O) (sb:∀i,ContDiffOn ℝ ∞ (pb.phase i) O)
    (sc:∀i,ContDiffOn ℝ ∞ (pc.phase i) O) (w:Wordₛ) (j:Fin 3) :
    ContDiffOn ℝ ∞ (fun z↦quarticIntegerBinary ka kb kc chart z w j) O := by
  have aa:=pure_gram_binary_regular ka ka chart he opened inside ia ia sa sa w
  have ab:=pure_gram_binary_regular ka kb chart he opened inside ia ib sa sb w
  have ba:=pure_gram_binary_regular kb ka chart he opened inside ib ia sb sa w
  have ac:=pure_gram_binary_regular ka kc chart he opened inside ia ic sa sc w
  have ca:=pure_gram_binary_regular kc ka chart he opened inside ic ia sc sa w
  have bb:=pure_gram_binary_regular kb kb chart he opened inside ib ib sb sb w
  fin_cases j
  · exact aa.neg
  · exact (ab.add ba).neg
  · exact ((ac.add ca).add bb).neg

/-- Read both quadratures of the actual integer word before conjugating by
the Gaussian. The tests use the source metric projection at the displaced
material point. The compact mask acts once on each of the two readings. -/
theorem MaterialHaarRoom.pure_quartic_schwartz_source
    {qFrame : ℕ} {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
    {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
    {body:Host→∀k,Set (NativeMarkSource 96 k)} {F₁:M→Target}
    {chart:OpenPartialHomeomorph M Model} {σ₁:ℝ} {N₁:NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc:Model} (P:MaterialHaarRoom law body N₁ yc) (j:Fin P.count) (c:Model) (hc:c∈P.window)
    (t:body (P.sheet j) (P.arity j)) (he:chart∈maximalAtlas IM ∞ M)
    {A B C:QuarticWeight n M} {pa:WeightCarrierTable A} {pb:WeightCarrierTable B} {pc:WeightCarrierTable C}
    (ka:LiftedWeightCarriers pa Wordₛ) (kb:LiftedWeightCarriers pb Wordₛ) (kc:LiftedWeightCarriers pc Wordₛ)
    (ia:∀i,ContMDiff IM 𝓘(ℝ,Target) ∞ (A.imagField i))
    (ib:∀i,ContMDiff IM 𝓘(ℝ,Target) ∞ (B.imagField i))
    (ic:∀i,ContMDiff IM 𝓘(ℝ,Target) ∞ (C.imagField i))
    (sa:∀i,ContDiffOn ℝ ∞ (pa.phase i) (P.window∩chart.target))
    (sb:∀i,ContDiffOn ℝ ∞ (pb.phase i) (P.window∩chart.target))
    (sc:∀i,ContDiffOn ℝ ∞ (pc.phase i) (P.window∩chart.target))
    (χ:Model→ℝ) (smooth:ContDiff ℝ ∞ χ) (compact:HasCompactSupport χ)
    (support:tsupport χ⊆P.window∩chart.target)
    (label:Letter) (harmonic:ℤ) (grade:Fin 3) (d:ℝ) (hd:0<d) :
    let w:Wordₛ:=Finsupp.single label harmonic
    let field:=P.original j
    let left:=field.angular.left (c,field.offset c+P.samplingRadius • t.val)
    let rows:=quarticFoldedSourceRows N₁.stress ka kb kc chart chart w grade χ
    let test:=fun x i↦metricKernelProjection (N₁.metric x) (N₁.row x) (left i)
    ∃g:Fin 2→SchwartzMap Model ℂ,
      (∀i Y,let x:=c+d • Y
        g i Y=(((rows.1 x (test x i):ℝ):ℂ)+Complex.I*((rows.2 x (test x i):ℝ):ℂ))/2) ∧
      (∀x∈P.window,∀i,test x i∈(N₁.row x).ker) ∧
      (∀x∈P.window∩chart.target,∀u v,
        integerReturnPrincipal N₁.stress rows u v x=
          (χ x:ℂ)*(foldedIntegerSource (integerQuarticForcingTable ka kb kc chart u v x grade) w+
            foldedIntegerSource (integerQuarticForcingTable ka kb kc chart v u x grade) w)/2) := by
  intro word field left rows test
  let O:=P.window∩chart.target
  have op:IsOpen O:=P.openWindow.inter chart.open_target
  have binary:=fun a↦pure_quartic_binary_regular ka kb kc chart he op inter_subset_right ia ib ic sa sb sc a grade
  let H:=fun a z↦quarticIntegerBinary ka kb kc chart z a grade
  let re:=fun z↦integerFeedbackStressRead N₁.stress ((H word z).1+(H (-word) z).1)
  let im:=fun z↦integerFeedbackStressRead N₁.stress ((H (-word) z).2-(H word z).2)
  have reSmooth:ContDiffOn ℝ ∞ re O:=(integerFeedbackStressRead N₁.stress).contDiff.comp_contDiffOn
    ((binary word).fst.add (binary (-word)).fst)
  have imSmooth:ContDiffOn ℝ ∞ im O:=(integerFeedbackStressRead N₁.stress).contDiff.comp_contDiffOn
    ((binary (-word)).snd.sub (binary word).snd)
  have projections:=contDiffOn_metricKernelProjection N₁.metric N₁.row N₁.metricSmooth N₁.rowSmooth
    N₁.positive N₁.onto
  have inDomain:O⊆N₁.domain:=fun _ hx↦P.inDomain hx.1
  have tSmooth (i):ContDiffOn ℝ ∞ (fun z↦test z i) O :=
    (projections.mono inDomain).clm_apply contDiffOn_const
  let source (i:Fin 2) (z:Model):ℂ:=((re z (test z i):ℝ):ℂ)+Complex.I*((im z (test z i):ℝ):ℂ)
  have sSource i:ContDiffOn ℝ ∞ (source i) O :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (reSmooth.clm_apply (tSmooth i))).add
      (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn (imSmooth.clm_apply (tSmooth i))))
  let cut:=fun (i:Fin 2) z↦χ z • source i z
  have reg i:ContDiff ℝ ∞ (cut i) := ground_cut_extension O op _ (sSource i) χ smooth support
  have supp i:HasCompactSupport (cut i) := by
    apply compact.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport χ)
    exact fun z hz↦subset_tsupport χ (fun h↦hz (by simp [cut,h]))
  let div:Model≃L[ℝ]Model:=
    { toLinearEquiv := {
        toFun:=fun x↦d • x, invFun:=fun x↦d⁻¹ • x,
        left_inv:=fun x↦by simp [smul_smul,hd.ne'],
        right_inv:=fun x↦by simp [smul_smul,hd.ne'],
        map_add':=fun x y↦smul_add _ _ _, map_smul':=fun a x↦smul_comm _ _ _ }
      continuous_toFun:=by fun_prop
      continuous_invFun:=by fun_prop }
  let g:=fun i↦((1/2:ℂ) •
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ div
      (SchwartzMap.compSubConstCLM ℂ (-c) ((supp i).toSchwartzMap (reg i)))))
  let R:Model→Model:=(chart:M→Model) ∘ (chart.symm:Model→M)
  have localId {x:Model} (hx:x∈chart.target):R=ᶠ[𝓝 x] id:=
    Filter.eventually_of_mem (chart.open_target.mem_nhds hx) (fun z hz↦chart.right_inv hz)
  have same {x:Model} (hx:x∈chart.target):
      rows.1 x=χ x • re x ∧ rows.2 x=χ x • im x := by
    have der:fderiv ℝ R x=ContinuousLinearMap.id ℝ Model:=by rw [(localId hx).fderiv_eq,fderiv_id]
    have val:R x=x:=chart.right_inv hx
    change χ x • integerFeedbackStressRead _ (((H word (R x)).1+(H (-word) (R x)).1).bilinearComp
      (fderiv ℝ R x) (fderiv ℝ R x))=_ ∧
      χ x • integerFeedbackStressRead _ (((H (-word) (R x)).2-(H word (R x)).2).bilinearComp
      (fderiv ℝ R x) (fderiv ℝ R x))=_
    rw [der,val];exact ⟨rfl,rfl⟩
  refine ⟨g,?_,fun z hz i↦metricKernelProjection_mem (N₁.metric z) (N₁.positive z (P.inDomain hz))
    (N₁.row z) (N₁.onto z (P.inDomain hz)) _,?_⟩
  · intro i Y x
    change (1/2:ℂ)*cut i (d • Y- -c)=_
    rw [sub_neg_eq_add,add_comm (d • Y) c]
    change (1/2:ℂ)*cut i x=_
    by_cases h:x∈O
    · rw [(same h.2).1,(same h.2).2]
      simp [cut,source,Complex.real_smul,_root_.smul_apply];ring
    · have zero:χ x=0:=image_eq_zero_of_notMem_tsupport (fun ht↦h (support ht))
      simp [cut,rows,quarticFoldedSourceRows,zero]
  · intro x hx u v
    have principal:=quarticFoldedSourceRows_principal N₁.stress ka kb kc chart chart word grade χ x u v
    change integerReturnPrincipal N₁.stress rows u v x=(χ x:ℂ)*
      (foldedIntegerSource (integerQuarticForcingTable ka kb kc chart (fderiv ℝ R x u) (fderiv ℝ R x v) (R x) grade) word+
       foldedIntegerSource (integerQuarticForcingTable ka kb kc chart (fderiv ℝ R x v) (fderiv ℝ R x u) (R x) grade) word)/2 at principal
    simpa only [(localId hx.2).fderiv_eq,fderiv_id,ContinuousLinearMap.id_apply,
      (show R x=x from chart.right_inv hx.2)] using principal

end ActualPureQuarticSource

#print axioms MaterialHaarRoom.pure_quartic_schwartz_source

section PhysicalOrdinaryReturnRows

open Matrix CriticalEmbedding.Endpoint CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport IsManifold
open scoped ComplexConjugate RealInnerProductSpace MatrixOrder

local notation "axisₛ" => (fun i:Fin n↦EuclideanSpace.single i (1:ℝ))

/-- A row of the frozen first-order operator after its linear carrier has
been stripped. Its multiplication coefficient is the corresponding actual
covector column of the physical phase equations. -/
def physicalOrdinaryStressRow (m:ℝ) (X F:Fin n→ℂ) (f:SchwartzMap Model ℂ) (x:Model) : ℂ :=
  (∑i,X i * fderiv ℝ (f:Model→ℂ) x (axisₛ i)) -
    Complex.I*(m:ℂ)*(∑i,F i*(x i:ℂ))*f x

private theorem physical_chirp_direction (m:ℝ) (B:Model→L[ℝ]Model→L[ℝ]ℝ)
    (symmetric:∀u v,B u v=B v u) (e:Model≃L[ℝ]Model) (f:SchwartzMap Model ℂ) (x v:Model) :
    let T:=physicalSchwartzTransport m 0 B e (0:Model)
    let phase:=physicalSchwartzChirp m 0 B x
    fderiv ℝ (T f:Model→ℂ) x v =
      phase*(fderiv ℝ (f:Model→ℂ) (e x) (e v)+Complex.I*(m:ℂ)*(B x v:ℂ)*f (e x)) := by
  intro T phase
  have qb:HasFDerivAt (fun y:Model↦B y y) (B x+B.flip x) x := by
    convert! B.hasFDerivAt.clm_apply (hasFDerivAt_id x) using 1
  have flip:B.flip x=B x:=ContinuousLinearMap.ext (fun v↦symmetric v x)
  have half:HasFDerivAt (fun y↦(1/2:ℝ)*B y y) (B x) x := by
    convert (qb.const_smul (1/2:ℝ)) using 1
    rw [flip,←two_smul ℝ (B x),smul_smul]
    norm_num
  let C:Model→L[ℝ]ℂ:=Complex.ofRealCLM.comp (B x)
  have hφ:HasFDerivAt (physicalSchwartzChirp m 0 B) (phase • ((Complex.I*(m:ℂ)) • C)) x := by
    have hh:HasFDerivAt (fun y:Model↦(((1/2:ℝ)*B y y:ℝ):ℂ)) C x :=
      Complex.ofRealCLM.hasFDerivAt.comp x half
    convert (hh.const_smul (Complex.I*(m:ℂ))).cexp using 1
    · funext y
      simp only [physicalSchwartzChirp,physicalRealPhase,_root_.zero_apply,zero_add,Pi.smul_apply,smul_eq_mul]
      congr 1; push_cast; ring
    · congr 1
      simp only [phase,physicalSchwartzChirp,physicalRealPhase,_root_.zero_apply,zero_add,Pi.smul_apply,smul_eq_mul]
      congr 1; push_cast; ring
  have composed:HasFDerivAt (fun y:Model↦f (e y))
      ((fderiv ℝ (f:Model→ℂ) (e x)).comp e.toContinuousLinearMap) x :=
    (((f.smooth 1).differentiable (by simp)).differentiableAt.hasFDerivAt).comp x e.toContinuousLinearMap.hasFDerivAt
  have eq:(T f:Model→ℂ)=physicalSchwartzChirp m 0 B * fun y↦f (e y):=by
    funext y;simp only [T,physicalSchwartzTransport_apply,sub_zero,Pi.mul_apply]
  rw [eq,(hφ.mul composed).fderiv]
  simp [C,phase,ContinuousLinearMap.comp_apply,smul_eq_mul];ring

theorem physical_coordinate_expand (L:Model→L[ℝ]ℂ) (x:Model) :
    L x=∑i,(x i:ℂ)*L (axisₛ i) := by
  let b:=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have h:=congrArg L (b.sum_repr x)
  simpa [b,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr,map_sum,
    map_smul,Complex.real_smul] using h.symm

private theorem physical_weighted_dot (S:Matrix (Fin n) (Fin n) ℝ) (v:Fin n→ℂ)
    (r:ℝ) (e:Model≃L[ℝ]Model) (read:∀u,e u=r • Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) S u)
    (L:Model→L[ℝ]ℂ) :
    ∑i,v i*L (e (axisₛ i))=(r:ℂ)*∑k,((S.map Complex.ofRealHom)*ᵥv) k*L (axisₛ k) := by
  have basis (i k:Fin n):(e (axisₛ i)) k=r*S k i := by
    rw [read]
    change r*(S *ᵥ (Pi.single i 1)) k=_
    simp [Matrix.mulVec,dotProduct,Pi.single_apply]
  simp_rw [physical_coordinate_expand L (e (axisₛ _)),basis,Complex.ofReal_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  have hof (t : ℝ) : Complex.ofRealHom t = (t : ℂ) := rfl
  simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,hof,Finset.sum_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem physical_mark_symmetric (H:Matrix (Fin n) (Fin n) ℂ)
    (symm:H.transpose=H) (part:ℂ→L[ℝ]ℝ) (u v:Model) :
    markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) part u v=
      markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) part v u := by
  apply congrArg part
  exact materialPhaseBilinear_symmetric H symm _ _

private theorem physical_whitening_inner (H:Matrix (Fin n) (Fin n) ℂ)
    (symm:H.transpose=H) (m:ℝ) (e:Model≃L[ℝ]Model)
    (mass:∀v,‖e v‖^2=(2*m)*markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM v v) (u v:Model) :
    inner ℝ (e u) (e v)=(2*m)*markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM u v := by
  have h:=mass (u+v)
  simp only [map_add,_root_.add_apply,←real_inner_self_eq_norm_sq,
    inner_add_left,inner_add_right] at h
  have hu:=mass u
  have hv:=mass v
  rw [←real_inner_self_eq_norm_sq] at hu hv
  rw [real_inner_comm (e u) (e v),physical_mark_symmetric H symm Complex.imCLM v u] at h
  linarith only [hu,hv,h]

private theorem physical_weighted_position (H:Matrix (Fin n) (Fin n) ℂ)
    (symmetric:H.transpose=H) (m:ℝ) (e:Model≃L[ℝ]Model)
    (S:Matrix (Fin n) (Fin n) ℝ) (read:∀u,e u=Real.sqrt (2*m) • Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) S u)
    (energy:∀v,‖e v‖^2=(2*m)*markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM v v)
    (v:Fin n→ℂ) (x:Model) :
    (Real.sqrt (2*m):ℂ)*(∑k,((S.map Complex.ofRealHom)*ᵥv) k*((e x k:ℝ):ℂ)) =
      (2*(m:ℂ))*(∑i,v i*((markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM x (axisₛ i):ℝ):ℂ)) := by
  let eval:Model→L[ℝ]ℂ:=Complex.ofRealCLM.comp (innerSL ℝ (e x))
  have col (i:Fin n):eval (axisₛ i)=((e x i:ℝ):ℂ):=by
    simp [eval,ContinuousLinearMap.comp_apply,EuclideanSpace.inner_single_right]
  have pair (i:Fin n):eval (e (axisₛ i))=
      2*(m:ℂ)*((markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM x (axisₛ i):ℝ):ℂ):=by
    change ((inner ℝ (e x) (e (axisₛ i)):ℝ):ℂ)=_
    rw [physical_whitening_inner H symmetric m e energy];push_cast;ring
  have sum:=physical_weighted_dot S v (Real.sqrt (2*m)) e read eval
  simp only [col,pair] at sum
  rw [←sum,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _↦by ring)

private theorem physical_column_read (H:Matrix (Fin n) (Fin n) ℂ) (symm:H.transpose=H)
    (X F:Matrix (Fin n) (Fin 2) ℂ) (matched:H*X=F) (j:Fin 2) (x:Model) :
    let B:=markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM
    let Q:=markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
    ∑i,F i j*(x i:ℂ)=
      (∑k,X k j*(B x (axisₛ k):ℂ))+Complex.I*(∑k,X k j*(Q x (axisₛ k):ℂ)) := by
  intro B Q
  have hval (k:Fin n):((B x (axisₛ k):ℝ):ℂ)+Complex.I*((Q x (axisₛ k):ℝ):ℂ)=
      ∑i,(x i:ℂ)*H i k := by
    rw [show B x (axisₛ k)=(materialPhaseBilinear H (WithLp.ofLp x) (Pi.single k 1)).re from rfl,
      show Q x (axisₛ k)=(materialPhaseBilinear H (WithLp.ofLp x) (Pi.single k 1)).im from rfl,
      mul_comm Complex.I,Complex.re_add_im,materialPhaseBilinear_apply]
    simp [Matrix.mulVec,dotProduct,Pi.single_apply,apply_ite]
  rw [←matched,Finset.mul_sum,←Finset.sum_add_distrib]
  simp_rw [show ∀ k:Fin n,X k j*(B x (axisₛ k):ℂ)+Complex.I*(X k j*(Q x (axisₛ k):ℂ))=
      X k j*((B x (axisₛ k):ℂ)+Complex.I*(Q x (axisₛ k):ℂ)) from fun _↦by ring,
    hval,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _↦Finset.sum_congr rfl (fun _ _↦by ring))

private theorem physical_row_value (m:ℝ) (a:Fin n→ℂ) (f:SchwartzMap Model ℂ) (x:Model) (up:Bool) :
    let b:=fun i↦if up then conj (a i) else a i
    let sign:ℂ:=if up then -1 else 1
    physicalSchwartzRow m a up f x=(Real.sqrt (2*m):ℂ)*
      ((∑i,b i*(x i:ℂ))*f x/2 + sign*(∑i,b i*fderiv ℝ (f:Model→ℂ) x (axisₛ i))) := by
  intro b sign
  have mulX (i:Fin n) : (SchwartzMap.smulLeftCLM ℂ (fun z:Model↦(z i:ℂ)/2) f) x =
      ((x i:ℂ)/2)*f x := physicalGaussianHalfCoordinate_apply i f x
  cases up <;>
    simp only [physicalSchwartzRow,b,sign,ite_false,ite_true,Bool.false_eq_true,
      _root_.smul_apply,_root_.sum_apply,_root_.add_apply,_root_.sub_apply,
      smul_eq_mul,LineDeriv.lineDerivOpCLM_apply,SchwartzMap.lineDerivOp_apply_eq_fderiv,
      mulX]
  all_goals
    congr 1
    simp only [Finset.sum_mul,div_eq_mul_inv,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- Conjugate the annihilation and creation operators on the same physical
Schwartz field. The term linear in the offset uses the actual covector column
through the graph equation H X = F. -/
theorem physical_ordinary_whitened_rows
    (H:Matrix (Fin n) (Fin n) ℂ) (symm:H.transpose=H)
    (X F:Matrix (Fin n) (Fin 2) ℂ) (matched:H*X=F)
    (m:ℝ) (e:Model≃L[ℝ]Model) (S:Matrix (Fin n) (Fin n) ℝ)
    (read:∀u,e u=Real.sqrt (2*m) • Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) S u)
    (energy:∀u,‖e u‖^2=(2*m)*markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM u u)
    (j:Fin 2) (f:SchwartzMap Model ℂ) (x:Model) :
    let U:=S.map Complex.ofRealHom*X
    let B:=markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM
    let T:=physicalSchwartzTransport m 0 B e (0:Model)
    T (physicalSchwartzRow m (U.col j) false f) x=physicalOrdinaryStressRow m (X.col j) (F.col j) (T f) x ∧
    T (physicalSchwartzRow m (U.col j) true f) x= -physicalOrdinaryStressRow m (fun i↦conj (X i j))
      (fun i↦conj (F i j)) (T f) x := by
  intro U B T
  let Q:=markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
  let R:=Real.sqrt (2*m)
  let phase:=physicalSchwartzChirp m 0 B x
  let atX:=f (e x)
  let Du:=fun i↦fderiv ℝ (f:Model→ℂ) (e x) (axisₛ i)
  let Dt:=fun i↦fderiv ℝ (T f:Model→ℂ) x (axisₛ i)
  let sum (a b:Fin n→ℂ):ℂ:=∑i,a i*b i
  let y₀:=fun i:Fin n↦(x i:ℂ)
  let y₁:=fun i:Fin n↦(e x i:ℂ)
  let qr:=fun i:Fin n↦(B x (axisₛ i):ℂ)
  let qi:=fun i:Fin n↦(Q x (axisₛ i):ℂ)
  let a:=X.col j
  let c:=F.col j
  let b:=U.col j
  have transform (v:Fin n→ℂ):sum v Dt =
      phase*((R:ℂ)*sum ((S.map Complex.ofRealHom)*ᵥv) Du+
        Complex.I*(m:ℂ)*sum v qr*atX) := by
    have deriv:=fun i:Fin n↦physical_chirp_direction m B (physical_mark_symmetric H symm _) e f x (axisₛ i)
    have expanded:sum v Dt=phase*( (∑i,v i*fderiv ℝ (f:Model→ℂ) (e x) (e (axisₛ i)))+
        Complex.I*(m:ℂ)*sum v qr*atX) := by
      dsimp only [sum,Dt,atX,phase,qr,T]
      simp_rw [deriv]
      simp only [Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [expanded,physical_weighted_dot S v R e read]
  have mulY (v:Fin n→ℂ):
      (R:ℂ)*sum ((S.map Complex.ofRealHom)*ᵥv) y₁ = 2*(m:ℂ)*sum v qi :=
    physical_weighted_position H symm m e S read energy v x
  have normal:sum c y₀=sum a qr+Complex.I*sum a qi:=physical_column_read H symm X F matched j x
  let starVec:=fun v:Fin n→ℂ↦fun i↦conj (v i)
  have starReal (v:Fin n→ℂ) (v₀:Fin n→ℝ):
      conj (sum v (fun i↦(v₀ i:ℂ)))=sum (starVec v) (fun i↦(v₀ i:ℂ)):=by
    simp [sum,starVec,map_sum]
  have conjugate:sum (starVec c) y₀=sum (starVec a) qr-Complex.I*sum (starVec a) qi:=by
    have v:=congrArg (starRingEnd ℂ) normal
    change conj (sum c y₀)=_ at v
    simpa only [map_add,map_mul,Complex.conj_I,y₀,qr,qi,starReal,neg_mul,sub_eq_add_neg] using v
  have mb:(S.map Complex.ofRealHom)*ᵥa=b:=rfl
  have mc:(S.map Complex.ofRealHom)*ᵥ(starVec a)=starVec b := by
    have hof (t : ℝ) : Complex.ofRealHom t = (t : ℂ) := rfl
    ext i
    simp only [starVec,a,b,U,Matrix.mulVec,dotProduct,Matrix.col_apply,Matrix.mul_apply,
      Matrix.map_apply,map_sum,map_mul,hof,Complex.conj_ofReal]
  have s₀:=transform a
  have s₁:=transform (starVec a)
  have m₀:=mulY a
  have m₁:=mulY (starVec a)
  rw [mb] at s₀ m₀
  rw [mc] at s₁ m₁
  have restored:T f x=phase*atX:=by simp [T,phase,atX,physicalSchwartzTransport_apply]
  constructor
  · rw [physicalSchwartzTransport_apply,sub_zero,physical_row_value]
    change phase*((R:ℂ)*(sum b y₁*atX/2+1*sum b Du))=
      sum a Dt-Complex.I*(m:ℂ)*sum c y₀*(T f x)
    rw [restored,s₀,normal]
    linear_combination (norm := (ring_nf <;> simp [Complex.I_sq] <;> ring)) (phase*atX/2)*m₀
  · rw [physicalSchwartzTransport_apply,sub_zero,physical_row_value]
    change phase*((R:ℂ)*(sum (starVec b) y₁*atX/2+-1*sum (starVec b) Du))=
      -(sum (starVec a) Dt-Complex.I*(m:ℂ)*sum (starVec c) y₀*(T f x))
    rw [restored,s₁,conjugate]
    linear_combination (norm := (ring_nf <;> simp [Complex.I_sq] <;> ring)) (phase*atX/2)*m₁

/-- The original first-order equation on each of the two actual missing stress
rows. All functions and their Cartesian derivatives are in the physical
offset variable, and both coefficient columns come from the selected mark. -/
theorem MaterialHaarRoom.pure_draw_physical_rows
    {qFrame : ℕ} {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
    {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
    {body:Host→∀k,Set (NativeMarkSource 96 k)} {F₁:M→Target}
    {chart:OpenPartialHomeomorph M Model} {σ₁:ℝ} {N₁:NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc:Model} (P:MaterialHaarRoom law body N₁ yc) (j:Fin P.count) (c:Model) (hc:c∈P.window)
    (t:body (P.sheet j) (P.arity j)) {ε₀:ℝ} (positive:0<ε₀)
    (selected:Endpoint.SpectralSeparated (P.fieldRatio j c t) ε₀) (m:ℝ) (hm:0<m)
    {floor cap:ℝ} (lower:0<floor) (upper:0≤cap)
    (paid:P.PolynomialGaussianBounds P.samplingRadius floor cap) (g:Fin 2→SchwartzMap Model ℂ) :
    let field:=P.original j
    let pt:=(c,field.offset c+P.samplingRadius • t.val)
    let pair:=nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
      (field.frequency pt) (field.angular.right pt) (field.angular.left pt)
    ∃X Y:SchwartzMap Model ℂ,∀i y,
      physicalOrdinaryStressRow m (pair.1.col i) (pair.2.col i) X y+
        physicalOrdinaryStressRow m (fun a↦conj (pair.1 a i)) (fun a↦conj (pair.2 a i)) Y y=g i y := by
  intro field pt pair
  let H:=field.angular.hessian pt
  let S:=CFC.sqrt (H.map Complex.im)
  let mark:=P.sheetPolynomial j 1 pt 0
  let B:=markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM
  let Q:=markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
  have hb:mark.chirp=B:=by simp [mark,MaterialHaarRoom.sheetPolynomial,B,H,field,pt]
  have hq:mark.damping=Q:=by simp [mark,MaterialHaarRoom.sheetPolynomial,Q,H,field,pt]
  obtain ⟨e,columns,read,mass,_,_,X,Y,rows,_⟩:=P.pure_draw_whitened_pair j c hc t positive selected m hm lower upper paid g
  have data:=field.angular.physical pt (field.inside c hc t)
  have first (i:Fin 2) (f:SchwartzMap Model ℂ) (y:Model):=
    physical_ordinary_whitened_rows H data.2.2.1 pair.1 pair.2 data.2.2.2.1 m e S read
      (fun z↦(mass z).trans (congrArg (fun V:Model→L[ℝ]Model→L[ℝ]ℝ↦(2*m)*V z z) hq)) i f y
  let inverse:=physicalSchwartzUntransport m 0 B e (0:Model)
  refine ⟨X,Y,fun i y↦?_⟩
  have actual:=congrArg (fun f:SchwartzMap Model ℂ↦f y) (rows i)
  change (physicalSchwartzTransport m 0 mark.chirp e (0:Model)
       (physicalSchwartzRow m _ false (physicalSchwartzUntransport m 0 mark.chirp e (0:Model) X)-
        physicalSchwartzRow m _ true (physicalSchwartzUntransport m 0 mark.chirp e (0:Model) Y))) y=g i y at actual
  rw [hb,columns,map_sub,_root_.sub_apply,(first i (inverse X) y).1,
    (first i (inverse Y) y).2,physicalSchwartzTransport_untransport,
    physicalSchwartzTransport_untransport,sub_neg_eq_add] at actual
  exact actual

/-- Solve the projected physical equations of the quartic table for one positive
integer return on the original letter. The right sides are evaluated before the
Gaussian inverse, using the spatial metric and the actual two input velocities. -/
theorem MaterialHaarRoom.pure_quartic_physical_rows
    {qFrame : ℕ} {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
    {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
    {body:Host→∀k,Set (NativeMarkSource 96 k)} {F₁:M→Target}
    {chart:OpenPartialHomeomorph M Model} {σ₁:ℝ} {N₁:NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc:Model} (P:MaterialHaarRoom law body N₁ yc) (j:Fin P.count) (c:Model) (hc:c∈P.window)
    (t:body (P.sheet j) (P.arity j)) {ε₀:ℝ} (positive:0<ε₀)
    (selected:Endpoint.SpectralSeparated (P.fieldRatio j c t) ε₀)
    {floor cap:ℝ} (lower:0<floor) (upper:0≤cap) (paid:P.PolynomialGaussianBounds P.samplingRadius floor cap)
    {Letter:Type*} [DecidableEq Letter] (he:chart∈maximalAtlas IM ∞ M)
    {A B C:QuarticWeight n M} {pa:WeightCarrierTable A} {pb:WeightCarrierTable B} {pc:WeightCarrierTable C}
    (ka:LiftedWeightCarriers pa (Letter→₀ℤ)) (kb:LiftedWeightCarriers pb (Letter→₀ℤ))
    (kc:LiftedWeightCarriers pc (Letter→₀ℤ))
    (ia:∀i,ContMDiff IM 𝓘(ℝ,Target) ∞ (A.imagField i))
    (ib:∀i,ContMDiff IM 𝓘(ℝ,Target) ∞ (B.imagField i))
    (ic:∀i,ContMDiff IM 𝓘(ℝ,Target) ∞ (C.imagField i))
    (sa:∀i,ContDiffOn ℝ ∞ (pa.phase i) (P.window∩chart.target))
    (sb:∀i,ContDiffOn ℝ ∞ (pb.phase i) (P.window∩chart.target))
    (sc:∀i,ContDiffOn ℝ ∞ (pc.phase i) (P.window∩chart.target))
    (χ:Model→ℝ) (smooth:ContDiff ℝ ∞ χ) (compact:HasCompactSupport χ)
    (support:tsupport χ⊆P.window∩chart.target)
    (label:Letter) (harmonic:ℤ) (hm:0<harmonic) (grade:Fin 3) (d:ℝ) (hd:0<d) :
    let w:Letter→₀ℤ:=Finsupp.single label harmonic
    let field:=P.original j
    let pt:=(c,field.offset c+P.samplingRadius • t.val)
    let pair:=nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
      (field.frequency pt) (field.angular.right pt) (field.angular.left pt)
    let rows:=quarticFoldedSourceRows N₁.stress ka kb kc chart chart w grade χ
    ∃X Y:SchwartzMap Model ℂ,∀i y,let z:=c+d • y
      let v:=metricKernelProjection (N₁.metric z) (N₁.row z) (field.angular.left pt i)
      physicalOrdinaryStressRow harmonic (pair.1.col i) (pair.2.col i) X y+
        physicalOrdinaryStressRow harmonic (fun a↦conj (pair.1 a i)) (fun a↦conj (pair.2 a i)) Y y=
          (((rows.1 z v:ℝ):ℂ)+Complex.I*((rows.2 z v:ℝ):ℂ))/2 := by
  intro w field pt pair rows
  obtain ⟨g,reading,_,_⟩:=P.pure_quartic_schwartz_source j c hc t he ka kb kc ia ib ic sa sb sc
    χ smooth compact support label harmonic grade d hd
  obtain ⟨X,Y,solve⟩:=P.pure_draw_physical_rows j c hc t positive selected harmonic
    (by exact_mod_cast hm) lower upper paid g
  exact ⟨X,Y,fun i y↦(solve i y).trans (reading i y)⟩

end PhysicalOrdinaryReturnRows
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
