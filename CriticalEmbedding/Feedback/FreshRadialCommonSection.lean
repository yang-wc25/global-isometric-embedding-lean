import CriticalEmbedding.Feedback.FreshRadialSameSlope

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Filter Function Metric Matrix
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open scoped Classical Topology BigOperators ContDiff Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {κ ν : Type*} [Fintype κ] [Fintype ν] {d : ℕ}

local notation "Block" => (κ → ν → ℂ)


/-- A cut on the preinstallation symbol space. There is no site, mesh,
transport coefficient or sampling radius among the parameters. -/
structure FreshPivotCut (κ ν : Type*) [Fintype κ] [Fintype ν] (d : ℕ) where
  probe : Matrix (Fin d) κ ℂ
  cols : Matrix ν (Fin d) ℂ
  center : κ → ν → ℂ
  radius : ℝ
  positive : 0 < radius
  unit : ∀ x ∈ closedBall center (2*radius), (probe * (Matrix.of x) * cols).det ≠ 0

namespace FreshPivotCut
variable (P : FreshPivotCut κ ν d)

abbrev entry (i : ν) (a : κ) (x : Block) :=
  pivotComplement P.probe P.cols (Matrix.of x) i a

def carrier := ball P.center (P.radius/2)
def region := ball P.center (2*P.radius)
def core := closedBall P.center P.radius

theorem inside : P.core ⊆ P.region :=
  closedBall_subset_ball (by linarith [P.positive])

theorem reach {x : Block} (hx : x ∈ P.carrier) {y : Block} (step : dist y x ≤ P.radius/2) :
    y ∈ P.core :=
  mem_closedBall.mpr ((dist_triangle y x P.center).trans
    (by linarith [show dist x P.center < P.radius/2 from mem_ball.mp hx]))

theorem det {x : Block} (hx : x ∈ P.region) : (P.probe * (Matrix.of x) * P.cols).det ≠ 0 :=
  P.unit x (ball_subset_closedBall hx)

theorem solves {x : Block} (hx : x ∈ P.region)
    (rank : Module.finrank ℂ (Matrix.of x).mulVecLin.range ≤ d) :
    ∀ v ∈ (Matrix.of x).mulVecLin.range,
    (Matrix.of x) *ᵥ (pivotComplement P.probe P.cols (Matrix.of x) *ᵥ v) = v := by
  apply pivotComplement_spec P.probe P.cols (Matrix.of x) (isUnit_iff_ne_zero.mpr (P.det hx))
  simpa only [Fintype.card_fin] using rank

theorem smooth (i : ν) (a : κ) : ContDiffOn ℝ ∞ (P.entry i a) P.region := by
  have reg (a : κ) (i : ν) : ContDiffOn ℝ ∞ (fun x : Block => (Matrix.of x) a i) P.region := by
    change ContDiffOn ℝ ∞ (fun x : Block => x a i) _
    fun_prop
  exact pivotComplement_smooth P.probe P.cols reg (fun _ hx => P.det hx) i a

end FreshPivotCut

private theorem fresh_pivot_local (x : Block) (rank : ∃ (probe : Matrix (Fin d) κ ℂ) (cols : Matrix ν (Fin d) ℂ), probe*Matrix.of x*cols=1) :
    ∃ P : FreshPivotCut κ ν d, x ∈ P.carrier := by
  obtain ⟨probe,cols,test⟩ := rank
  let f := fun y : Block => (probe * Matrix.of y * cols).det
  have reg : Continuous f := by
    simp only [f,Matrix.det_apply',Matrix.mul_apply,Matrix.of_apply]
    fun_prop
  have top : f x ≠ 0 := by unfold f; rw [test,Matrix.det_one]; exact one_ne_zero
  have withinCore : {y | f y ≠ 0} ∈ 𝓝 x := (isOpen_ne_fun reg continuous_const).mem_nhds top
  obtain ⟨r,p,within⟩ := Metric.mem_nhds_iff.mp withinCore
  let P : FreshPivotCut κ ν d := ⟨probe,cols,x,r/4,by positivity,
    fun y hy => within (closedBall_subset_ball (show 2*(r/4) < r by linarith) hy)⟩
  exact ⟨P,Metric.mem_ball_self (half_pos P.positive)⟩

/-- All jets of all sections in this finite book are charged before
choosing an angular law, a site, an observer, or a buffer width. -/
structure FreshPivotBook (κ ν : Type*) [Fintype κ] [Fintype ν] (d : ℕ) (K : Set (κ → ν → ℂ)) where
  net : Finset (FreshPivotCut κ ν d)
  covers : ∀ x ∈ K, ∃ P ∈ net, x ∈ P.carrier
  margin : ℝ
  pos : 0 < margin
  reserve : ∀ P ∈ net, margin ≤ P.radius/2

theorem freshRadial_pivot_price (K : Set Block) (compact : IsCompact K)
    (rank : ∀ x ∈ K, ∃ (probe : Matrix (Fin d) κ ℂ) (cols : Matrix ν (Fin d) ℂ),
      probe*Matrix.of x*cols=1) :
    Nonempty (FreshPivotBook κ ν d K) := by
  let V := fun P : FreshPivotCut κ ν d => P.carrier
  have all : K ⊆ ⋃ P, V P := fun x hx => mem_iUnion.mpr (fresh_pivot_local x (rank x hx))
  obtain ⟨net,cv⟩ := compact.elim_finite_subcover V (fun _ => isOpen_ball) all
  let c := fun P : FreshPivotCut κ ν d => (P.radius/2)⁻¹
  have pos (P) : 0 < c P := inv_pos.mpr (half_pos P.positive)
  let S := ∑ P ∈ net,c P
  have nn : 0 ≤ S := Finset.sum_nonneg fun P _ => (pos P).le
  have cover : ∀ x ∈ K, ∃ P ∈ net, x ∈ P.carrier := by
    intro x hx
    obtain ⟨P,mem,hit⟩ := mem_iUnion₂.mp (cv hx)
    exact ⟨P,mem,hit⟩
  refine ⟨⟨net,cover,(1+S)⁻¹,inv_pos.mpr (by linarith),?_⟩⟩
  intro P hp
  have lower : c P ≤ S := Finset.single_le_sum (fun U _ => (pos U).le) hp
  simpa only [c,one_div,inv_inv] using one_div_le_one_div_of_le (pos P)
    (show c P ≤ 1+S by linarith)

namespace FreshPivotBook
variable {K : Set (κ → ν → ℂ)} (B : FreshPivotBook κ ν d K)

def atMark (x : Block) (hx : x ∈ K) := (B.covers x hx).choose

theorem withinCore {x : Block} (hx : x ∈ K) {y : Block} (gap : dist y x ≤ B.margin) :
    y ∈ (B.atMark x hx).core :=
  (B.atMark x hx).reach (B.covers x hx).choose_spec.2
    (gap.trans (B.reserve _ (B.covers x hx).choose_spec.1))

def image : Set (ν → κ → ℂ) :=
  ⋃ P ∈ B.net, (fun y : Block => fun i a => P.entry i a y) '' P.core

theorem compact_image : IsCompact B.image := by
  apply B.net.isCompact_biUnion
  intro P _
  exact (isCompact_closedBall P.center P.radius).image_of_continuousOn
    (continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun a =>
      ((P.smooth i a).continuousOn.mono P.inside))

theorem read {x : Block} (hx : x ∈ K) {y : Block} (gap : dist y x ≤ B.margin) :
    (fun i a => (B.atMark x hx).entry i a y) ∈ B.image :=
  mem_iUnion₂.mpr ⟨B.atMark x hx,(B.covers x hx).choose_spec.1,y,B.withinCore hx gap,rfl⟩

end FreshPivotBook
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped Classical ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M]
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000
set_option synthInstance.maxSize 1800
set_option synthInstance.maxHeartbeats 180000

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {d : ℝ // 0 < d}
variable {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}

open PrimaryGaussianTransport CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped InnerProductSpace Matrix ComplexOrder
variable {k : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "Qn" => CriticalEmbedding.E k
local notation "Col" => Fin n → MvPolynomial (Fin n) ℂ
open Metric

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : M → CriticalEmbedding.E (criticalDim n)} {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)}
variable {σ : ℝ} (N : NormalMeanChart S k F e σ) {o : CriticalEmbedding.E n}
variable (c : KernelAtlasChart N.row (N.row o).ker o)
variable (basis : Module.Basis κ ℝ (N.row o).ker)
open OrdinaryRecursionMaterial
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
local notation "Carrier" => (κ → Fin n → ℂ)
local notation "Args" => ((κ → S) × StrongDual ℝ X)
local notation "RowData" => ((S →L[ℝ] Qn) × StrongDual ℝ X)

private theorem freshRadial_real_pivot (A : Matrix κ (Fin n) ℝ) :
    ∃ (probe : Matrix (Fin A.rank) κ ℝ)
      (cols : Matrix (Fin n) (Fin A.rank) ℝ), probe*A*cols=1 := by
  classical
  let τ := Fin (Module.finrank ℝ A.mulVecLin.range)
  let basis := Module.finBasis ℝ A.mulVecLin.range
  obtain ⟨lift,right⟩ := A.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective
    A.mulVecLin.range_rangeRestrict
  let col : (τ → ℝ) →ₗ[ℝ] ((Fin n) → ℝ) :=
    lift.comp basis.equivFun.symm.toLinearMap
  let read : (κ → ℝ) →ₗ[ℝ] (τ → ℝ) :=
    basis.equivFun.toLinearMap.comp A.mulVecLin.range.subtype.leftInverse
  refine ⟨read.toMatrix',col.toMatrix',?_⟩
  have values (v : τ → ℝ) : (read.toMatrix'*A*col.toMatrix') *ᵥ v=v := by
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    simp only [LinearMap.toMatrix'_mulVec,LinearMap.comp_apply]
    change basis.equivFun (A.mulVecLin.range.subtype.leftInverse
      (A *ᵥ lift (basis.equivFun.symm v)))=v
    have eq : A *ᵥ lift (basis.equivFun.symm v) = (basis.equivFun.symm v : κ → ℝ) :=
      congrArg Subtype.val (DFunLike.congr_fun right (basis.equivFun.symm v))
    rw [eq]
    change basis.equivFun (A.mulVecLin.range.subtype.leftInverse
      (A.mulVecLin.range.subtype (basis.equivFun.symm v))) = v
    rw [LinearMap.leftInverse_apply_of_inj A.mulVecLin.range.ker_subtype, basis.equivFun.apply_symm_apply]
  ext i j
  have entry := congrFun (values (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one,Matrix.col_apply,Matrix.one_apply,Pi.single_apply,eq_comm] using entry

private theorem freshRadial_map_mul {α β γ : Type*} [Fintype β]
    (X₀ : Matrix α β ℝ) (Y₀ : Matrix β γ ℝ) :
    X₀.map Complex.ofRealHom * Y₀.map Complex.ofRealHom = (X₀*Y₀).map Complex.ofRealHom := by
  ext i j : 2
  simp only [Matrix.mul_apply,Matrix.map_apply,map_sum,map_mul]

private theorem freshRadial_imaginary_pivot (A : Matrix κ (Fin n) ℝ)
    (rk : A.rank+2=n) :
    ∃ (probe : Matrix (Fin (n-2)) κ ℂ)
      (cols : Matrix (Fin n) (Fin (n-2)) ℂ),
      probe*(Complex.I • A.map Complex.ofRealHom)*cols=1 := by
  have real : ∃ (probe : Matrix (Fin (n-2)) κ ℝ)
      (cols : Matrix (Fin n) (Fin (n-2)) ℝ), probe*A*cols=1 := by
    rw [show n-2=A.rank by omega]
    exact freshRadial_real_pivot A
  obtain ⟨P,C,pc⟩ := real
  refine ⟨Complex.I⁻¹ • P.map Complex.ofRealHom,C.map Complex.ofRealHom,?_⟩
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ Complex.I_ne_zero,one_smul,
    freshRadial_map_mul P A,freshRadial_map_mul (P*A) C,pc]
  ext i j : 2
  simp only [Matrix.map_apply,Matrix.one_apply,apply_ite Complex.ofRealHom,map_one,map_zero]

def freshRadial_symbolRead (j : S ≃ₗ[ℝ] SymmetricSquare X) (u : Args) : Carrier :=
  fun a i => Complex.I * freshRadial_entry j u.2 i (u.1 a)

theorem freshRadial_symbolRead_continuous (j : S ≃ₗ[ℝ] SymmetricSquare X) :
    Continuous (freshRadial_symbolRead (κ:=κ) j) := by
  refine continuous_pi fun a => continuous_pi fun i => ?_
  let β := InnerProductSpace.toDual ℝ X (EuclideanSpace.basisFun (Fin n) ℝ i)
  let H := contractionKernelCovectorOperator j.toLinearMap β
  change Continuous (fun x : Args => Complex.I * (mixedStressCovector j x.2 β (x.1 a):ℂ))
  simp only [mixedStressCovector_apply]
  exact continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_snd.clm_apply (H.continuous.comp ((continuous_apply a).comp continuous_fst))))

theorem freshRadial_symbolRead_apply (T : OrdinaryRecursionMaterial N c Z)
    (q : Z) (hq : q ∈ T.domain) :
    T.symbol basis q = Matrix.of (freshRadial_symbolRead N.stress
      (fun i => c.inclusion (T.center q) (basis i),T.frequency q)) := by
  ext a i : 2
  let z := T.center q
  let w := c.inclusion z (basis a)
  have fix : nativeGraphRows N c basis z z a = w := by
    have src := c.inclusion_eq z (T.center_inside hq) (basis a)
    have ker : N.row z w = 0 := by
      rw [show w = _ from src]
      exact (c.fiberEquiv z (T.center_inside hq) (basis a)).property
    change w - metricRowRightInverse (N.metric z) (N.row z) (N.row z w) = w
    rw [ker,map_zero,sub_zero]
  change Complex.I * freshRadial_entry N.stress (T.frequency q) i
    (nativeGraphRows N c basis z z a) = Complex.I * freshRadial_entry N.stress (T.frequency q) i w
  rw [fix]

/-- Move the actual old basis through its fixed coordinates. Projecting
once is insufficient; the second term is the chart-coordinate error. -/
theorem freshRadial_frame_motion
    (b : OrthonormalBasis κ ℝ (N.row o).ker)
    (z : X) (hz : z ∈ c.domain) (inside : z ∈ N.domain)
    (coord : ‖c.coordinates‖ ≤ 1) (inc : ‖c.inclusion z‖ ≤ 2) (a : κ) :
    ‖c.inclusion z (freshRadial_basis N c b a) - (b a:S)‖ ≤
      3 * ‖graphMaterialProjection N z - graphMaterialProjection N o‖ := by
  let w : S := b a
  let v : S := graphMaterialProjection N z w
  have inKer : v ∈ (N.row z).ker := N.kernelPart_mem inside w
  have id₀ : graphMaterialProjection N o w=w := by
    change w - metricRowRightInverse (N.metric o) (N.row o) (N.row o w)=w
    rw [show N.row o w = 0 from (b a).property,map_zero,sub_zero]
  have variation : ‖v - w‖ ≤ ‖graphMaterialProjection N z - graphMaterialProjection N o‖ := by
    have tr := (graphMaterialProjection N z - graphMaterialProjection N o).le_opNorm w
    have un : ‖w‖ = 1 := b.orthonormal.norm_eq_one a
    rw [ContinuousLinearMap.sub_apply,id₀,un,mul_one] at tr
    exact tr
  have co : c.coordinates w = freshRadial_basis N c b a :=
    c.coordinates_eq o c.center_mem (b a)
  have eq : c.inclusion z (c.coordinates v) = v := by
    rw [c.inclusion_eq z hz,c.coordinates_eq z hz ⟨v,inKer⟩,
      ContinuousLinearEquiv.apply_symm_apply]
  have second : ‖c.inclusion z (freshRadial_basis N c b a)-v‖ ≤ 2 * ‖v-w‖ := by
    have t := (c.coordinates.le_opNorm (v-w)).trans (mul_le_mul_of_nonneg_right coord (norm_nonneg _))
    rw [one_mul] at t
    have e := ((c.inclusion z).le_opNorm (c.coordinates (v-w))).trans
      (mul_le_mul inc t (norm_nonneg _) (by norm_num))
    rw [map_sub,map_sub,co,eq,norm_sub_rev] at e
    exact e
  have tri := dist_triangle (c.inclusion z (freshRadial_basis N c b a)) v w
  simp only [dist_eq_norm] at tri
  exact tri.trans (by linarith)

theorem freshRadial_anchor_pivots (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (K : Set RowData) (ck : IsCompact K)
    (dim : ∀ p ∈ K, Module.finrank ℝ p.1.ker = Fintype.card κ)
    (ordinary : ∀ p ∈ K, Module.finrank ℝ (mixedStressPencil j p.1 p.2).ker=2) :
    ∃ A : Set Args, IsCompact A ∧
      (∀ p ∈ K, ∀ b : OrthonormalBasis κ ℝ p.1.ker, ((fun i => (b i:S)),p.2) ∈ A) ∧
      ∀ x ∈ A, ∃ (probe : Matrix (Fin (n-2)) κ ℂ) (cols : Matrix (Fin n) (Fin (n-2)) ℂ),
        probe*Matrix.of (freshRadial_symbolRead j x)*cols=1 := by
  let good : Set (RowData × (κ → S)) :=
    (⋂ a:κ, {x | x.1.1 (x.2 a)=0}) ∩
      (⋂ a:κ, ⋂ l:κ, {x | inner ℝ (x.2 a) (x.2 l) = if a=l then 1 else 0})
  have closed : IsClosed good := by
    apply IsClosed.inter
    · exact isClosed_iInter fun a => isClosed_eq
        (continuous_fst.fst.clm_apply ((continuous_apply a).comp continuous_snd)) continuous_const
    · exact isClosed_iInter fun a => isClosed_iInter fun l =>
        isClosed_eq (((continuous_apply a).comp continuous_snd).inner (𝕜:=ℝ)
          ((continuous_apply l).comp continuous_snd)) continuous_const
  let A := (K ×ˢ closedBall (0:κ → S) 1) ∩ good
  letI := FiniteDimensional.proper ℝ (κ → S)
  have cp : IsCompact A := (ck.prod (isCompact_closedBall _ _)).inter_right closed
  let read : (RowData × (κ → S)) → Args := fun x => (x.2,x.1.2)
  refine ⟨read '' A,cp.image (continuous_snd.prodMk continuous_fst.snd),?_,?_⟩
  · intro p hp b
    let w := fun a => (b a:S)
    have wb : ‖w‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      (fun a => (b.orthonormal.norm_eq_one a).le)
    refine ⟨(p,w),⟨⟨hp,mem_closedBall_zero_iff.mpr wb⟩,?_,?_⟩,rfl⟩
    · exact mem_iInter.mpr fun a => (b a).property
    · exact mem_iInter.mpr fun a => mem_iInter.mpr fun l =>
        orthonormal_iff_ite.mp b.orthonormal a l
  · rintro _ ⟨⟨p,w⟩,⟨⟨hp,_⟩,hw,orth⟩,rfl⟩
    let f : κ → p.1.ker := fun a => ⟨w a,mem_iInter.mp hw a⟩
    have ofr : Orthonormal ℝ f :=
      orthonormal_iff_ite.mpr fun a l => mem_iInter.mp (mem_iInter.mp orth a) l
    let e₀ := basisOfLinearIndependentOfCardEqFinrank' f ofr.linearIndependent (dim p hp).symm
    have eq : Matrix.of (freshRadial_symbolRead j (read (p,w))) =
        Complex.I • (nativeRealCarrier j p.1 p.2 e₀).map Complex.ofRealHom := by
      ext a i : 2
      have ha : e₀ a=f a := congrFun
        (coe_basisOfLinearIndependentOfCardEqFinrank' f ofr.linearIndependent (dim p hp).symm) a
      simp only [nativeRealCarrier,Matrix.smul_apply,Matrix.map_apply,ha]
      rfl
    rw [eq]
    exact freshRadial_imaginary_pivot _ (nativeRealCarrier_rank j p.1 p.2 e₀ (ordinary p hp))

theorem freshRadial_swept_section (T : OrdinaryRecursionMaterial N c Z)
    (sub : c.domain ⊆ N.domain) (balance : Module.finrank ℝ S = Module.finrank ℝ (CriticalEmbedding.E k)+n)
    (p : Z) (hp : p ∈ T.domain) {K : Set Carrier} (B : FreshPivotBook κ (Fin n) (n-2) K)
    (x : Carrier) (hx : x ∈ K)
    (gap : dist (fun a i => T.symbol basis p a i) x ≤ B.margin) :
    let P := B.atMark x hx
    (P.probe*T.symbol basis p*P.cols).det ≠ 0 ∧
    (fun i a => sectionAt T basis P.probe P.cols p i a) ∈ B.image ∧
    ∀ v ∈ (T.symbol basis p).mulVecLin.range,
      T.symbol basis p *ᵥ (sectionAt T basis P.probe P.cols p *ᵥ v) = v := by
  intro P
  let y : Carrier := fun a i => T.symbol basis p a i
  have inside : y ∈ P.region := P.inside (B.withinCore hx gap)
  have hc := T.center_inside hp
  have hd := sub hc
  have rk : Module.finrank ℂ (T.symbol basis p).mulVecLin.range = n-2 := by
    have h := ordinary_physical_symbol_rank N (T.center p) hd (T.frequency p)
      (T.rightMark p) (T.leftMark p) (T.hessian p) (T.sample p hp)
      (nativeGraphFrame N c basis (T.center p) hc)
      (normalChart_cokernel_dimension N (T.center p) hd balance) (T.ordinary p hp)
    change Module.finrank ℂ (Complex.I • physicalKernelSymbol N.stress
      (nativeGraphRows N c basis (T.center p)) (T.frequency p) (T.center p)).mulVecLin.range = n-2
    rw [nativeGraphRows_same N c basis (T.center p) hc]
    exact Nat.eq_sub_of_add_eq h
  exact ⟨P.det inside,B.read hx gap,P.solves inside rk.le⟩

/-- The anchor law is compact before the installation. One pivot works
for every shifted angle, every permissible centre, and every history
order at the same fixed seed. -/
theorem freshRadial_common_section (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (K : Set RowData) (ck : IsCompact K)
    (dim : ∀ p ∈ K, Module.finrank ℝ p.1.ker = Fintype.card κ)
    (ordinary : ∀ p ∈ K, Module.finrank ℝ (mixedStressPencil j p.1 p.2).ker=2) :
    ∃ δ > (0:ℝ), ∃ R : Set (Fin n → κ → ℂ), IsCompact R ∧
      ∀ {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
        (N : NormalMeanChart S k F e σ) {o : X}
        (c : KernelAtlasChart N.row (N.row o).ker o)
        (b : OrthonormalBasis κ ℝ (N.row o).ker) (ξ : StrongDual ℝ X),
      N.stress=j → c.domain ⊆ N.domain → ‖c.coordinates‖ ≤ 1 →
      Module.finrank ℝ S = Module.finrank ℝ (CriticalEmbedding.E k)+n →
      (N.row o,ξ) ∈ K →
      ∃ (probe : Matrix (Fin (n-2)) κ ℂ) (cols : Matrix (Fin n) (Fin (n-2)) ℂ),
        ∀ (T : OrdinaryRecursionMaterial N c Z) (p : Z), p ∈ T.domain →
          ‖c.inclusion (T.center p)‖ ≤ 2 →
          ‖graphMaterialProjection N (T.center p) - graphMaterialProjection N o‖ ≤ δ →
          ‖T.frequency p - ξ‖ ≤ δ →
          let e₀ := freshRadial_basis N c b
          (probe*T.symbol e₀ p*cols).det ≠ 0 ∧
          (fun i a => sectionAt T e₀ probe cols p i a) ∈ R ∧
          ∀ v ∈ (T.symbol e₀ p).mulVecLin.range,
            T.symbol e₀ p *ᵥ (sectionAt T e₀ probe cols p *ᵥ v) = v := by
  obtain ⟨A,ca,holds,pivots⟩ := freshRadial_anchor_pivots j K ck dim ordinary
  let read := freshRadial_symbolRead (κ:=κ) j
  have cc : Continuous read := freshRadial_symbolRead_continuous j
  have hasPivot : ∀ q ∈ read '' A, ∃ (probe : Matrix (Fin (n-2)) κ ℂ)
      (cols : Matrix (Fin n) (Fin (n-2)) ℂ), probe*Matrix.of q*cols=1 := by
    rintro _ ⟨a,ha,rfl⟩
    exact pivots a ha
  obtain ⟨B⟩ := freshRadial_pivot_price _ (ca.image cc) hasPivot
  letI := FiniteDimensional.proper ℝ Args
  have thick : IsCompact (cthickening 1 A) := ca.cthickening
  obtain ⟨ε,ep,move⟩ := Metric.uniformContinuousOn_iff_le.mp
    (thick.uniformContinuousOn_of_continuous cc.continuousOn) B.margin B.pos
  let δ := min 1 ε / 3
  have dp : 0 < δ := by unfold δ; positivity
  have fe : 3*δ ≤ ε := by unfold δ; linarith [min_le_right (1:ℝ) ε]
  have un : 3*δ ≤ 1 := by unfold δ; linarith [min_le_left (1:ℝ) ε]
  refine ⟨δ,dp,B.image,B.compact_image,?_⟩
  intro F e σ N o c b ξ st sub coord bal hk
  let x : Args := (fun a => (b a:S),ξ)
  have hx : x ∈ A := holds _ hk b
  have member : read x ∈ read '' A := mem_image_of_mem _ hx
  let P := B.atMark (read x) member
  refine ⟨P.probe,P.cols,?_⟩
  intro T p hp inc hpj freq e₀
  let z := T.center p
  let y : Args := (fun a => c.inclusion z (e₀ a),T.frequency p)
  have hy : dist y x ≤ 3*δ := by
    rw [Prod.dist_eq]
    apply max_le
    · rw [dist_eq_norm]
      apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 3*δ)).mpr
      intro a
      exact (freshRadial_frame_motion N c b z (T.center_inside hp)
        (sub (T.center_inside hp)) coord inc a).trans (mul_le_mul_of_nonneg_left hpj (by norm_num))
    · rw [dist_eq_norm]
      exact freq.trans (by linarith)
  have gap : dist (fun a i => T.symbol e₀ p a i) (read x) ≤ B.margin := by
    rw [freshRadial_symbolRead_apply N c e₀ T p hp,st]
    exact move y (mem_cthickening_of_dist_le y x 1 A hx (hy.trans un))
      x (mem_cthickening_of_dist_le x x 1 A hx (by simp)) (hy.trans fe)
  exact freshRadial_swept_section N c e₀ T sub bal p hp B (read x) member gap

#print axioms freshRadial_pivot_price
#print axioms freshRadial_anchor_pivots
#print axioms freshRadial_swept_section
#print axioms freshRadial_common_section
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
