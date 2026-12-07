import CriticalEmbedding.Endpoint.SpatialPrimaryPolarization
import CriticalEmbedding.Endpoint.SpatialLatticeQuadrature
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.Integral

/-!
# Native physical centers in the translated lattice formula

For spacing r the sites are the native points −r m in the compact
material support. These are determined before the observation x. In the
offset variable the same sites are x/d+(r/d)m. Observation derivatives
are first taken at a fixed site and only then evaluated on this lattice.
-/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper
open scoped ContDiff Topology BigOperators Classical NNReal ENNReal InnerProductSpace
namespace CriticalEmbedding.Endpoint
open Convergence Convergence.Smoothing GaussianPrimary

section Lattice

variable {n : ℕ}
local notation "X" => E n
local notation "Ix" => Fin n → ℤ

def nativeIntegerPoint (m : Ix) : X := WithLp.toLp 2 (fun j ↦ (m j : ℝ))

def physicalLatticeSite (r : ℝ) (m : Ix) : X := (-r) • nativeIntegerPoint m

theorem physicalLatticeSite_original (r : {s : ℝ // 0 < s}) (m : Ix) :
    physicalLatticeSite (r:ℝ) m = nativeGridCenter (0:X) r (-m) := by
  ext j
  simp [physicalLatticeSite,nativeIntegerPoint,nativeGridCenter,PiLp.smul_apply,neg_mul]

theorem physicalLatticeSites_finite (K : Set X) (hK : IsCompact K) {r : ℝ} (hr : 0 < r) :
    {m : Ix | physicalLatticeSite r m ∈ K}.Finite := by
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  obtain ⟨B,hB⟩ := exists_nat_gt (A/r)
  let C : Set ℤ := Icc (-(B:ℤ)) (B:ℤ)
  have box : {m : Ix | ∀ j, m j ∈ C}.Finite := Set.Finite.pi' (fun _ ↦ Set.finite_Icc _ _)
  apply box.subset
  intro m hm j
  have h := (PiLp.norm_apply_le (physicalLatticeSite r m) j).trans (hA _ hm)
  change ‖-r*(m j : ℝ)‖ ≤ A at h
  rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos hr] at h
  have le : |(m j : ℝ)| ≤ (B:ℝ) :=
    ((le_div_iff₀ hr).mpr (by simpa [mul_comm] using h)).trans hB.le
  have b := abs_le.mp le
  exact ⟨by exact_mod_cast b.1,by exact_mod_cast b.2⟩

/-- The finite set is exactly the original compact-support test on the
physical centers. It is independent of the offset width and target. -/
def physicalLatticeSites (K : Set X) (hK : IsCompact K) (r : {s : ℝ // 0 < s}) : Finset Ix :=
  (physicalLatticeSites_finite K hK r.property).toFinset

@[simp] theorem mem_physicalLatticeSites (K : Set X) (hK : IsCompact K) (r : {s : ℝ // 0 < s}) (m : Ix) :
    m ∈ physicalLatticeSites K hK r ↔ physicalLatticeSite (r:ℝ) m ∈ K := Set.Finite.mem_toFinset _

def siteOffset (d : ℝ) (x z : X) : X := d⁻¹ • (x-z)

theorem siteOffset_grid {d : ℝ} (x : X) (r : ℝ) (m : Ix) :
    siteOffset d x (physicalLatticeSite r m) = d⁻¹ • x+(r/d) • nativeIntegerPoint m := by
  simp only [siteOffset,physicalLatticeSite,neg_smul,sub_neg_eq_add,smul_add,smul_smul,div_eq_mul_inv]
  rw [mul_comm d⁻¹ r]

theorem offset_original_site {d : ℝ} (hd : d ≠ 0) (x z : X) :
    x-d • siteOffset d x z = z := by
  simp only [siteOffset,smul_smul,mul_inv_cancel₀ hd,one_smul,sub_sub_cancel]

/-- Native offset integrand at one observation. The subtraction is
taken in the originating chart and keeps the center dependence of every
matrix and density. -/
def shiftedSpatialPrimary (H : X × X → ℂ) (d : ℝ) (x y : X) : ℂ :=
  H (x-d • y,y)

theorem shiftedSpatialPrimary_compact (H : X × X → ℂ) {K : Set X} (hK : IsCompact K)
    (outside : ∀ z ∉ K, ∀ y, H (z,y) = 0) {d : ℝ} (hd : d ≠ 0) (x : X) :
    HasCompactSupport (shiftedSpatialPrimary H d x) := by
  let s := (fun z : X ↦ siteOffset d x z) '' K
  have cont : Continuous (fun z : X ↦ siteOffset d x z) := by unfold siteOffset; fun_prop
  have cs : IsCompact s := hK.image cont
  apply HasCompactSupport.intro cs
  intro y hy
  apply outside
  intro h
  apply hy
  refine ⟨x-d • y,h,?_⟩
  simp [siteOffset,smul_smul,hd]

def shiftedSpatialSchwartz (H : X × X → ℂ) (smooth : ContDiff ℝ ∞ H) {K : Set X} (hK : IsCompact K)
    (outside : ∀ z ∉ K, ∀ y, H (z,y) = 0) {d : ℝ} (hd : d ≠ 0) (x : X) :
    SchwartzMap X ℂ :=
  (shiftedSpatialPrimary_compact H hK outside hd x).toSchwartzMap
    (smooth.comp ((contDiff_const.sub (contDiff_id.const_smul d)).prodMk contDiff_id))

/-- Truncation of the infinite lattice is an equality of actual site
values, including every derivative that is already part of H. The
finite set need not cover the whole translated offset lattice. -/
theorem shiftedSpatialPrimary_lattice_sum (H : X × X → ℂ) (K : Set X) (hK : IsCompact K)
    (outside : ∀ z ∉ K, ∀ y, H (z,y) = 0) (r : {s : ℝ // 0 < s}) {d : ℝ} (hd : d ≠ 0) (x : X) :
    (∑' m : Ix, shiftedSpatialPrimary H d x (d⁻¹ • x + ((r:ℝ)/d) • nativeIntegerPoint m)) =
      ∑ m ∈ physicalLatticeSites K hK r, H (physicalLatticeSite (r:ℝ) m,siteOffset d x (physicalLatticeSite (r:ℝ) m)) := by
  have eq (m : Ix) : shiftedSpatialPrimary H d x (d⁻¹ • x + ((r:ℝ)/d) • nativeIntegerPoint m) =
      H (physicalLatticeSite (r:ℝ) m,siteOffset d x (physicalLatticeSite (r:ℝ) m)) := by
    rw [← siteOffset_grid]
    unfold shiftedSpatialPrimary
    rw [offset_original_site hd]
  simp_rw [eq]
  apply tsum_eq_sum
  intro m hm
  exact outside _ (fun h ↦ hm ((mem_physicalLatticeSites K hK r m).mpr h)) _

/-- The quadrature constant precedes every price, site support, mesh,
observation and width. There are N+n+2 genuine native L¹ terms. -/
theorem exists_physicalLattice_quadrature (n N : ℕ) :
    ∃ C > 0, ∀ (K : Set (E n)) (hK : IsCompact K) (r : {s : ℝ // 0 < s})
      (H : E n × E n → ℂ), ContDiff ℝ ∞ H → (∀ z ∉ K, ∀ y, H (z,y) = 0) →
      ∀ (d : ℝ) (x : E n), 0 < d → (r:ℝ) ≤ d →
      ‖(((r:ℝ)/d)^n) • (∑ m ∈ physicalLatticeSites K hK r,
        H (physicalLatticeSite (r:ℝ) m,siteOffset d x (physicalLatticeSite (r:ℝ) m))) -
        ∫ y, shiftedSpatialPrimary H d x y‖ ≤
      C*((r:ℝ)/d)^N*∑ j ∈ Finset.range (N+n+1+1), ∫ y, ‖iteratedFDeriv ℝ j (shiftedSpatialPrimary H d x) y‖ := by
  obtain ⟨C,hC,quad⟩ := exists_translated_lattice_quadrature_bound n N
  refine ⟨C,hC,?_⟩
  intro K hK r H smooth outside d x hd small
  let f := shiftedSpatialSchwartz H smooth hK outside hd.ne' x
  have bound := quad f ((r:ℝ)/d) (d⁻¹ • x) (div_pos r.property hd) ((div_le_one hd).mpr small)
  change ‖_ • (∑' m, shiftedSpatialPrimary H d x (d⁻¹ • x + ((r:ℝ)/d) • nativeIntegerPoint m)) - _‖ ≤ _ at bound
  rw [shiftedSpatialPrimary_lattice_sum H K hK outside r hd.ne' x] at bound
  exact bound

/-- Return to the originating center measure d⁻ⁿ dz, with no change to
the signed integrand or its angular law. This equality also covers the
zero-dimensional lattice. -/
theorem shiftedSpatialPrimary_original_volume (H : X × X → ℂ) {d : ℝ} (hd : 0 < d) (x : X) :
    (∫ y : X, shiftedSpatialPrimary H d x y) =
      (d^n)⁻¹ • (∫ z : X, H (z,siteOffset d x z)) := by
  let f := fun z : X ↦ H (z,siteOffset d x z)
  let g := fun y : X ↦ f (x-y)
  have same (y : X) : g (d • y) = shiftedSpatialPrimary H d x y := by
    change H (x-d • y,siteOffset d x (x-d • y)) = H (x-d • y,y)
    simp [siteOffset,smul_smul,hd.ne']
  have h := (Homeomorph.smulOfNeZero d hd.ne' : X ≃ₜ X).toMeasurableEquiv.measurableEmbedding.integral_map
    (μ := (volume : Measure X)) g
  change (∫ y, g y ∂Measure.map (fun t : X ↦ d • t) volume) = (∫ y, g (d • y)) at h
  simp_rw [same] at h
  rw [Measure.map_addHaar_smul volume hd.ne',integral_smul_measure,ENNReal.toReal_ofReal (abs_nonneg _),
    finrank_euclideanSpace,Fintype.card_fin,abs_of_pos (inv_pos.mpr (pow_pos hd n))] at h
  exact h.symm.trans (congrArg (fun t : ℂ ↦ (d^n)⁻¹ • t) (integral_sub_left_eq_self f volume x))

end Lattice

section Differentiated

variable {n : ℕ}
local notation "X" => E n

/-- Freeze the real physical site while taking the offset derivatives.
The center differential is zero in every slot. -/
def atSiteObservationRow (H : X × X → ℂ) (k : ℕ) (v : Fin k → X) (p : X × X) : ℂ :=
  iteratedFDeriv ℝ k H p (fun j ↦ ((0:X),v j))

theorem atSiteObservationRow_smooth (H : X × X → ℂ) (reg : ContDiff ℝ ∞ H) (k : ℕ) (v : Fin k → X) :
    ContDiff ℝ ∞ (atSiteObservationRow H k v) := by
  let e := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ X × X) ℂ (fun j ↦ ((0:X),v j))
  exact e.contDiff.comp (reg.iteratedFDeriv_right (m := ∞) (i := k) (by simp))

theorem atSiteObservationRow_fiber (H : X × X → ℂ) (reg : ContDiff ℝ ∞ H) (k : ℕ)
    (v : Fin k → X) (z y : X) :
    atSiteObservationRow H k v (z,y) = iteratedFDeriv ℝ k (fun u ↦ H (z,u)) y v := by
  let b : X × X := (z,0)
  let L := ContinuousLinearMap.inr ℝ X X
  have point (t : X) : b+L t = (z,t) := by simp [b,L]
  have h := congrArg (fun M : X [×k]→L[ℝ] ℂ ↦ M v) (material_affine_slice_jet H reg b L y k)
  simpa only [point,ContinuousMultilinearMap.compContinuousLinearMap_apply] using h.symm

theorem atSiteObservationRow_off (H : X × X → ℂ) (reg : ContDiff ℝ ∞ H) (k : ℕ)
    (v : Fin k → X) (K : Set X) (outside : ∀ z ∉ K, ∀ y, H (z,y) = 0) :
    ∀ z ∉ K, ∀ y, atSiteObservationRow H k v (z,y) = 0 := by
  intro z hz y
  rw [atSiteObservationRow_fiber H reg]
  have zero : (fun u ↦ H (z,u)) = fun _ ↦ (0:ℂ) := funext (outside z hz)
  simp [zero]

/-- The same derivative is the width-weighted jet in the actual
observation coordinate of the packet centered at z. Both the first
and all higher jets differentiate before the center sum is formed. -/
theorem atSiteObservationRow_physical (H : X × X → ℂ) (reg : ContDiff ℝ ∞ H) (k : ℕ)
    (v : Fin k → X) (z x : X) {d : ℝ} (hd : d ≠ 0) :
    atSiteObservationRow H k v (z,siteOffset d x z) =
      iteratedFDeriv ℝ k (fun t : X ↦ H (z,siteOffset d t z)) x (fun j ↦ d • v j) := by
  let f := fun y : X ↦ H (z,y)
  have sf : ContDiff ℝ ∞ f := reg.comp (contDiff_const.prodMk contDiff_id)
  let L := d⁻¹ • ContinuousLinearMap.id ℝ X
  let b := -(d⁻¹ • z)
  have move (t : X) : b+L t = siteOffset d t z := by
    simp [b,L,siteOffset,smul_sub,sub_eq_add_neg,add_comm]
  have dirs (j : Fin k) : L (d • v j) = v j := by simp [L,smul_smul,hd]
  have h := congrArg (fun A : X [×k]→L[ℝ] ℂ ↦ A (fun j ↦ d • v j))
    (material_affine_slice_jet f sf b L x k)
  rw [atSiteObservationRow_fiber H reg]
  simpa only [move,ContinuousMultilinearMap.compContinuousLinearMap_apply,dirs] using h.symm

/-- A single constant works simultaneously for all observation orders.
The number of L¹ terms is determined by the spatial quadrature order.
On the left one sees the actual weighted derivatives of positions
sampled at the previously fixed physical sites. -/
theorem exists_physicalLattice_observation_quadrature (n N : ℕ) :
    ∃ C > 0, ∀ (K : Set (E n)) (hK : IsCompact K) (r : {s : ℝ // 0 < s})
      (H : E n × E n → ℂ), ContDiff ℝ ∞ H → (∀ z ∉ K, ∀ y, H (z,y) = 0) →
      ∀ (d : ℝ) (x : E n), 0 < d → (r:ℝ) ≤ d → ∀ (k : ℕ) (v : Fin k → E n),
      let atSite := atSiteObservationRow H k v
      ‖(((r:ℝ)/d)^n) • (∑ m ∈ physicalLatticeSites K hK r,
          let z := physicalLatticeSite (r:ℝ) m
          iteratedFDeriv ℝ k (fun t : E n ↦ H (z,siteOffset d t z)) x (fun j ↦ d • v j)) -
        ∫ y, shiftedSpatialPrimary atSite d x y‖ ≤
      C*((r:ℝ)/d)^N*∑ j ∈ Finset.range (N+n+1+1), ∫ y,
        ‖iteratedFDeriv ℝ j (shiftedSpatialPrimary atSite d x) y‖ := by
  obtain ⟨C,hC,price⟩ := exists_physicalLattice_quadrature n N
  refine ⟨C,hC,?_⟩
  intro K hK r H reg outside d x hd small k v
  let row := atSiteObservationRow H k v
  have h := price K hK r row (atSiteObservationRow_smooth H reg k v)
    (atSiteObservationRow_off H reg k v K outside) d x hd small
  simpa only [row,atSiteObservationRow_physical H reg k v _ _ hd.ne'] using h

/-- Differentiating the translated lattice integrand now moves the
center by −d times each offset direction. This is different from the
fixed-site observation derivative. The identity keeps both terms from
the chain rule in every L¹ price. -/
theorem shiftedSpatialPrimary_jet (H : X × X → ℂ) (reg : ContDiff ℝ ∞ H)
    (d : ℝ) (x y : X) (j : ℕ) (v : Fin j → X) :
    iteratedFDeriv ℝ j (shiftedSpatialPrimary H d x) y v =
      iteratedFDeriv ℝ j H (x-d • y,y) (fun t ↦ ((-d) • v t,v t)) := by
  let L := ((-d) • ContinuousLinearMap.id ℝ X).prod (ContinuousLinearMap.id ℝ X)
  let b : X × X := (x,0)
  have move (t : X) : b+L t = (x-d • t,t) := by simp [b,L,sub_eq_add_neg]
  have dirs (i : Fin j) : L (v i) = ((-d) • v i,v i) := rfl
  have h := congrArg (fun T : X [×j]→L[ℝ] ℂ ↦ T v) (material_affine_slice_jet H reg b L y j)
  simpa only [move,ContinuousMultilinearMap.compContinuousLinearMap_apply,dirs] using h

end Differentiated

section Whitening

open CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04 Matrix
open scoped Matrix MatrixOrder ComplexOrder

variable {n : ℕ}
local notation "X" => E n
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

/-- Volume changes by the inverse absolute determinant when the
integration variable is sent through the actual real whitening map. -/
theorem native_linear_change_integral {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (W : X ≃L[ℝ] X) (f : X → Y) :
    (∫ y : X, f y) = |(LinearMap.det W.toLinearEquiv.toLinearMap)⁻¹| •
      (∫ t : X, f (W.symm t)) := by
  let c := |(LinearMap.det W.toLinearEquiv.toLinearMap)⁻¹|
  have nz := (LinearEquiv.isUnit_det' W.toLinearEquiv).ne_zero
  have moved : Measure.map W (volume : Measure X) = ENNReal.ofReal c • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume nz
  have h := (W.toHomeomorph.toMeasurableEquiv.measurableEmbedding.integral_map
    (μ := (volume : Measure X)) (fun t ↦ f (W.symm t)))
  change (∫ t, f (W.symm t) ∂Measure.map W volume) = ∫ y, f (W.symm (W y)) at h
  simpa only [moved,integral_smul_measure,ENNReal.toReal_ofReal (abs_nonneg _),W.symm_apply_apply] using h.symm

/-- The real Hessian is read directly from the elected complex entries. -/
def realDampingMatrix (H : Matrix (Fin n) (Fin n) ℂ) : Mat := fun i j ↦ (H i j).im

theorem realDampingMatrix_form (H : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℝ) :
    u ⬝ᵥ (realDampingMatrix H *ᵥ u) = (materialPhaseBilinear H u u).im := by
  rw [materialPhaseBilinear_apply]
  simp [realDampingMatrix,dotProduct,Matrix.mulVec,Complex.mul_im,Finset.mul_sum]

theorem realDampingMatrix_pos (H : Matrix (Fin n) (Fin n) ℂ) (symm : H.transpose = H)
    (pos : (phaseImaginaryWeight H).PosDef) : (realDampingMatrix H).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.isHermitian_iff_isSymm.mpr
    ext i j
    exact congrArg Complex.im (congrFun (congrFun symm i) j)
  · intro y nonzero
    rw [star_trivial,realDampingMatrix_form]
    have h := (materialScalarPhase_jet_and_decay 0 H symm pos).2.2.2.1 y nonzero
    simp only [materialScalarPhase,quadraticPhase_im] at h
    linarith

theorem dampingSqrt_det (A : Mat) (hA : A.PosDef) :
    (CFC.sqrt A).det = Real.sqrt A.det := by
  simpa using hA.posSemidef.det_sqrt

private theorem euclideanMatrix_det (A : Mat) : LinearMap.det A.toEuclideanLin = A.det := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,LinearMap.det_toLin]

/-- The positive matrix square root on the original Euclidean coordinates.
Its inverse is available already in dimension zero. -/
def nativeDampingSqrt (A : Mat) (hA : A.PosDef) : X ≃L[ℝ] X :=
  ((CFC.sqrt A).toEuclideanLin.equivOfDetNeZero (by
    rw [euclideanMatrix_det,dampingSqrt_det A hA]
    exact (Real.sqrt_pos.mpr hA.det_pos).ne')).toContinuousLinearEquiv

theorem nativeDampingSqrt_matrix (A : Mat) (hA : A.PosDef) :
    (nativeDampingSqrt A hA).toLinearEquiv.toLinearMap = (CFC.sqrt A).toEuclideanLin := by
  unfold nativeDampingSqrt LinearMap.equivOfDetNeZero
  exact LinearEquiv.coe_ofIsUnitDet _

theorem nativeDampingSqrt_norm (A : Mat) (hA : A.PosDef) (y : X) :
    ‖nativeDampingSqrt A hA y‖^2 = (WithLp.ofLp y) ⬝ᵥ (A *ᵥ WithLp.ofLp y) := by
  let W := CFC.sqrt A
  let v := WithLp.ofLp y
  have symm : W.transpose = W := (CFC.sqrt_nonneg A).posSemidef.isHermitian.isSymm
  have prod : W*W = A := by simpa only [pow_two] using CFC.sq_sqrt A hA.posSemidef.nonneg
  have eq : nativeDampingSqrt A hA y = WithLp.toLp 2 (W *ᵥ v) :=
    congrArg (fun L : X →ₗ[ℝ] X ↦ L y) (nativeDampingSqrt_matrix A hA)
  rw [eq,← real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  change (W *ᵥ v) ⬝ᵥ (W *ᵥ v) = v ⬝ᵥ (A *ᵥ v)
  calc
    (W *ᵥ v) ⬝ᵥ (W *ᵥ v) = (v ᵥ* Wᵀ) ⬝ᵥ (W *ᵥ v) := by rw [Matrix.vecMul_transpose]
    _ = v ⬝ᵥ (A *ᵥ v) := by rw [symm,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,prod]

theorem nativeDampingSqrt_jacobian (A : Mat) (hA : A.PosDef) :
    |(LinearMap.det (nativeDampingSqrt A hA).toLinearEquiv.toLinearMap)⁻¹| =
      (Real.sqrt A.det)⁻¹ := by
  rw [nativeDampingSqrt_matrix,euclideanMatrix_det,dampingSqrt_det]
  exact abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hA.det_pos))

/-- The map from the original offset coordinates to the whitened physical
offset. The chart basis may be nonorthonormal and is included here.
The determinant of the whole map, not just the Hessian matrix, then
enters the native volume conversion. -/
def nativeHessianWhitening (H : Matrix (Fin n) (Fin n) ℂ) (symm : H.transpose = H)
    (pos : (phaseImaginaryWeight H).PosDef) (coord : X ≃L[ℝ] (Fin n → ℝ)) : X ≃L[ℝ] X :=
  (coord.trans (EuclideanSpace.equiv (Fin n) ℝ).symm).trans
    (nativeDampingSqrt (realDampingMatrix H) (realDampingMatrix_pos H symm pos))

theorem nativeHessianWhitening_form (H : Matrix (Fin n) (Fin n) ℂ) (symm : H.transpose = H)
    (pos : (phaseImaginaryWeight H).PosDef) (coord : X ≃L[ℝ] (Fin n → ℝ)) (y : X) :
    ‖nativeHessianWhitening H symm pos coord y‖^2 = markHessianForm H coord Complex.imCLM y y := by
  unfold nativeHessianWhitening
  rw [ContinuousLinearEquiv.trans_apply,nativeDampingSqrt_norm]
  exact realDampingMatrix_form H (coord y)

/-- The determinant factor is obtained by a single genuine pushforward
of the native Lebesgue measure. -/
theorem nativeHessianWhitening_mass (H : Matrix (Fin n) (Fin n) ℂ) (symm : H.transpose = H)
    (pos : (phaseImaginaryWeight H).PosDef) (coord : X ≃L[ℝ] (Fin n → ℝ)) :
    let W := nativeHessianWhitening H symm pos coord
    nativeGaussianMass (markHessianForm H coord Complex.imCLM) =
      |(LinearMap.det W.toLinearEquiv.toLinearMap)⁻¹| * Real.pi ^ ((Module.finrank ℝ X : ℝ)/2) := by
  intro W
  let Q := markHessianForm H coord Complex.imCLM
  have read (t : X) : Q (W.symm t) (W.symm t) = ‖t‖^2 := by
    rw [← nativeHessianWhitening_form H symm pos coord]
    exact congrArg (fun a : X ↦ ‖a‖^2) (W.apply_symm_apply t)
  rw [nativeGaussianMass,native_linear_change_integral W]
  simp_rw [read]
  have gauss := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := X) (b := (1:ℝ)) zero_lt_one
  simpa [smul_eq_mul] using congrArg (fun t : ℝ ↦ |(LinearMap.det W.toLinearEquiv.toLinearMap)⁻¹|*t) gauss

/-- At each marked center the native packet positions and both tensor
directions are evaluated at the same physical point after whitening.
A center-dependent W stays inside the original angular integral. -/
theorem original_site_whitened_integral {Ω Y : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (law : Measure Ω) (center : X) (d J intensity : ℝ)
    (W : Ω → X ≃L[ℝ] X) (velocity : Ω → X → X → Y) :
    (∫ θ, (intensity*J) • (∫ y : X, velocity θ (center+d • y) y) ∂law) =
      ∫ θ, ((intensity*J)*|(LinearMap.det (W θ).toLinearEquiv.toLinearMap)⁻¹|) •
        (∫ t : X, velocity θ (center+d • (W θ).symm t) ((W θ).symm t)) ∂law := by
  apply integral_congr_ae
  apply ae_of_all
  intro θ
  rw [native_linear_change_integral (W θ) (fun y ↦ velocity θ (center+d • y) y),smul_smul]

/-- In the standard native Euclidean coframe the physical Gaussian
mass is exactly π^(n/2)/√det(Im H). In a general coframe the preceding
formula retains its separate change-of-basis determinant. -/
theorem nativeHessian_standard_mass (H : Matrix (Fin n) (Fin n) ℂ) (symm : H.transpose = H)
    (pos : (phaseImaginaryWeight H).PosDef) :
    nativeGaussianMass (markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM) =
      Real.pi ^ ((n:ℝ)/2) / Real.sqrt (realDampingMatrix H).det := by
  let coord := EuclideanSpace.equiv (Fin n) ℝ
  let A := realDampingMatrix H
  have hA := realDampingMatrix_pos H symm pos
  have eq : nativeHessianWhitening H symm pos coord = nativeDampingSqrt A hA := by
    ext y
    change nativeDampingSqrt A hA (coord.symm (coord y)) = _
    rw [coord.symm_apply_apply]
  have mass := nativeHessianWhitening_mass H symm pos coord
  dsimp only at mass
  rw [eq,nativeDampingSqrt_jacobian] at mass
  simpa [A,coord,finrank_euclideanSpace,div_eq_mul_inv,mul_comm] using mass

/-- The whole material-parameter derivative can be taken on either side.
Every dependence of the Hessian, actual site, angular law, intensity,
offsets and determinant remains under that derivative. This identity
uses no differentiation under the integral sign. -/
theorem moving_whitened_site_jet {Ω Z Y : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (law : Z → Measure Ω) (center : Z → X) (d J intensity : Z → ℝ)
    (W : Z → Ω → X ≃L[ℝ] X) (read : Z → Ω → X → X → Y) (q : ℕ) (p : Z) :
    iteratedFDeriv ℝ q (fun z ↦
      ∫ θ, (intensity z*J z) • (∫ y : X, read z θ (center z+d z • y) y) ∂(law z)) p =
    iteratedFDeriv ℝ q (fun z ↦ ∫ θ,
      ((intensity z*J z)*|(LinearMap.det (W z θ).toLinearEquiv.toLinearMap)⁻¹|) •
        (∫ t : X, read z θ (center z+d z • (W z θ).symm t) ((W z θ).symm t)) ∂(law z)) p := by
  apply congrArg (fun f : Z → Y ↦ iteratedFDeriv ℝ q f p)
  funext z
  exact original_site_whitened_integral (law z) (center z) (d z) (J z) (intensity z) (W z) (read z)

/-- At the actual offset of the selected site the original observation
is unchanged. This formula applies separately to every point of a
material family; its Jacobian is not used in a pointwise field. -/
theorem whitened_position_at_site (W : X ≃L[ℝ] X) {d : ℝ} (hd : d ≠ 0) (z x : X) :
    z+d • W.symm (W (siteOffset d x z)) = x := by
  rw [W.symm_apply_apply]
  simp [siteOffset,smul_smul,hd]

end Whitening
section OriginalMaterial

variable {n k : ℕ} {M ι P I : Type*} {S : Type}
  [Fintype ι] [Fintype I] [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) ι n M
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {Kθ : Set P} {site : Site} {i : ι} {σ : ℝ} {F : M → V} {D : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : D.domain) → PhysicalMeanCover D z.1 z.2 Kθ}

namespace SpatialGaussianFamily

variable (G : SpatialGaussianFamily A I) (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))

/-- The windowed original signed angular integral is globally smooth in
the center and offset together. The continuation can be evaluated
outside the center chart only where its compact multiplier vanishes. -/
theorem windowed_centerAmplitude_smooth (a : I) (t : MeanIntensityField A) (E : G.Coefficients a t)
    (j : ℕ) (χ : X → ℝ) (sc : ContDiff ℝ ∞ χ) (support : tsupport χ ⊆ D.domain)
    (read : StrongDual ℝ S →L[ℝ] ℂ) :
    ContDiff ℝ ∞ (fun p : X × X ↦ χ p.1 • read ((G.mother pol a).toTaylor.centerAmplitude t j p.2 p.1)) := by
  letI : CompactSpace Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  letI := G.law₀_finite
  let K := Kθ ×ˢ ({(0:ℝ)} ×ˢ E.compactCenters)
  have compact : IsCompact K := G.compactAngle.prod (isCompact_singleton.prod E.compact)
  obtain ⟨c,hc,lower⟩ := E.floor
  let A₀ := GaussianSourcePlan.angularMenu (G.menu a) E.raw E.smooth E.density E.smoothDensity K compact c hc lower
  let T := (G.transport a).symm.toContinuousLinearMap.comp D.ofNativeSlots
  let F₀ := gaussianTensorRead T A₀
  let J₀ := materialWidthCoefficient j F₀
  let H := angularIntegral G.law₀ ((↑) : Kθ → P) J₀
  have smoothJ := materialWidthCoefficient_smooth j F₀ (gaussianTensorRead_smooth T A₀)
  have smoothH := angularIntegral_smooth G.law₀ ((↑) : Kθ → P) continuous_subtype_val J₀ smoothJ
  have eq (p : X × X) : χ p.1 • read ((G.mother pol a).toTaylor.centerAmplitude t j p.2 p.1) =
      χ p.1 • read (H p) := by
    by_cases off : χ p.1 = 0
    · simp [off]
    have hx := support (subset_tsupport χ (show p.1 ∈ Function.support χ from off))
    have actual := GaussianSourcePlan.material_centerAmplitude_eq E.smooth E.smoothDensity K compact c hc lower
      E.openBuffer (E.realization (pol := pol)) j p.1 p.2 (E.centers p.1 hx) (Or.inl MeasurableEmbedding.id)
    exact congrArg (fun u ↦ χ p.1 • read u) actual
  simpa only [funext eq] using (sc.comp contDiff_fst).smul (read.contDiff.comp smoothH)

/-- Spatial quadrature of the original physical mother's coefficient,
after the same fixed-site observation derivative. The signed source
intensity, angular density, Jacobian and observation transport are
those of the material table read at the center. -/
theorem exists_original_material_quadrature (N : ℕ) :
    ∃ C > 0, ∀ (a : I) (t : MeanIntensityField A) (E : G.Coefficients a t)
      (j : ℕ) (χ : X → ℝ), ContDiff ℝ ∞ χ → ∀ hχ : HasCompactSupport χ,
      tsupport χ ⊆ D.domain → ∀ (read : StrongDual ℝ S →L[ℝ] ℂ) (r : {s : ℝ // 0<s})
      (d : ℝ) (x : X), 0 < d → (r:ℝ) ≤ d → ∀ (k : ℕ) (v : Fin k → X),
      let H := fun p : X × X ↦ χ p.1 • read ((G.mother pol a).toTaylor.centerAmplitude t j p.2 p.1)
      let row := atSiteObservationRow H k v
      ‖(((r:ℝ)/d)^n) • (∑ m ∈ physicalLatticeSites (tsupport χ) hχ r,
        let z := physicalLatticeSite (r:ℝ) m
        iteratedFDeriv ℝ k (fun q : X ↦ H (z,siteOffset d q z)) x (fun j ↦ d • v j)) -
        (d^n)⁻¹ • (∫ z : X, row (z,siteOffset d x z))‖ ≤
      C*((r:ℝ)/d)^N*∑ k ∈ Finset.range (N+n+1+1), ∫ y, ‖iteratedFDeriv ℝ k (shiftedSpatialPrimary row d x) y‖ := by
  obtain ⟨C,pos,fee⟩ := exists_physicalLattice_observation_quadrature n N
  refine ⟨C,pos,?_⟩
  intro a t E j χ sc hχ support read r d x hd small k v
  let H := fun p : X × X ↦ χ p.1 • read ((G.mother pol a).toTaylor.centerAmplitude t j p.2 p.1)
  have smooth := G.windowed_centerAmplitude_smooth pol a t E j χ sc support read
  have off (z : X) (hz : z ∉ tsupport χ) (y : X) : H (z,y) = 0 := by
    simp [H,image_eq_zero_of_notMem_tsupport hz]
  have h := fee (tsupport χ) hχ r H smooth off d x hd small k v
  dsimp only at h ⊢
  rw [shiftedSpatialPrimary_original_volume _ hd x] at h
  exact h

end SpatialGaussianFamily
end OriginalMaterial

section AngularMass

variable {Θ V : Type*} [MeasurableSpace Θ] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Normalization is confined to choosing angular nodes and weights.
Reconstruction and all continuum integrals keep μ. The zero measure
has zero normalized representative. -/
def samplingProbability (μ : Measure Θ) : Measure Θ := (μ univ)⁻¹ • μ

theorem samplingProbability_univ (μ : Measure Θ) [IsFiniteMeasure μ] (positive : μ univ ≠ 0) :
    IsProbabilityMeasure (samplingProbability μ) := by
  constructor
  change (μ univ)⁻¹ * μ univ = 1
  exact ENNReal.inv_mul_cancel positive (measure_ne_top μ _)

theorem originalLaw_of_samplingProbability (μ : Measure Θ) [IsFiniteMeasure μ] :
    (μ univ) • samplingProbability μ = μ := by
  by_cases zero : μ univ = 0
  · rw [measure_univ_eq_zero.mp zero]
    simp [samplingProbability]
  · rw [samplingProbability,smul_smul,ENNReal.mul_inv_cancel zero (measure_ne_top μ _),one_smul]

theorem samplingProbability_integral {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (μ : Measure Θ) [IsFiniteMeasure μ] (f : Θ → Y) :
    μ.real univ • (∫ θ, f θ ∂samplingProbability μ) = ∫ θ, f θ ∂μ := by
  calc
    _ = ∫ θ, f θ ∂((μ univ) • samplingProbability μ) :=
      (integral_smul_measure f (μ univ)).symm
    _ = _ := by rw [originalLaw_of_samplingProbability]

theorem samplingProbability_openPos [TopologicalSpace Θ] (μ : Measure Θ) [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] : (samplingProbability μ).IsOpenPosMeasure := by
  constructor
  intro O op inhabited
  change (μ univ)⁻¹ * μ O ≠ 0
  exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top μ _)) (op.measure_ne_zero μ inhabited)

theorem finiteLaw_zero_mass (μ : Measure Θ) [IsFiniteMeasure μ] (zero : μ.real univ = 0) : μ = 0 := by
  apply measure_univ_eq_zero.mp
  exact (ENNReal.toReal_eq_zero_iff.mp zero).resolve_right (measure_ne_top μ _)

/-- Before selecting any later marks the finite original law gives the
same open moment strata as its normalization. The restored finite
weights have exactly the original mass and original moment. -/
theorem exists_original_positive_moment_strata [TopologicalSpace Θ] [Nonempty Θ]
    (μ : Measure Θ) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] (f : Θ → V) (cf : Continuous f)
    (hi : Integrable f μ) (faithful : AffineMomentFaithful f) :
    ∃ (N : ℕ) (_ : 0 < N) (anchor : Fin N → Θ) (window : Fin N → Set Θ),
      (∀ j, IsOpen (window j) ∧ anchor j ∈ window j) ∧
      ∀ node : Fin N → Θ, (∀ j, node j ∈ window j) →
        ∃ R : PositiveMomentRule (samplingProbability μ) f N, R.node = node ∧
          (∀ j, 0 < μ.real univ*R.weight j) ∧
          ∑ j, μ.real univ*R.weight j = μ.real univ ∧
          ∑ j, (μ.real univ*R.weight j) • f (node j) = ∫ θ, f θ ∂μ := by
  have nonzero : μ univ ≠ 0 := isOpen_univ.measure_ne_zero μ univ_nonempty
  have mass : 0 < μ.real univ := ENNReal.toReal_pos nonzero (measure_ne_top μ _)
  letI := samplingProbability_univ μ nonzero
  letI := samplingProbability_openPos μ
  have integrable : Integrable f (samplingProbability μ) := hi.smul_measure (ENNReal.inv_ne_top.mpr nonzero)
  obtain ⟨N,hN,anchor,window,active,elect⟩ := exists_fixed_positive_moment_strata (samplingProbability μ)
    f cf integrable faithful
  refine ⟨N,hN,anchor,window,active,?_⟩
  intro node drawn
  obtain ⟨R,names,_⟩ := elect node drawn
  refine ⟨R,names,fun j ↦ mul_pos mass (R.positive j),?_,?_⟩
  · rw [← Finset.mul_sum,R.total,mul_one]
  · rw [← names]
    simp only [mul_smul,← Finset.smul_sum,R.moment,samplingProbability_integral]

/-- Restore the absolute error for every observation, even when the
original total mass is greater than one. The moment being tested need
not be one of the exactly integrated ones. -/
theorem original_positive_rule_error {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (μ : Measure Θ) [IsFiniteMeasure μ] {φ : Θ → V} {N : ℕ}
    (R : PositiveMomentRule (samplingProbability μ) φ N) (f : Θ → Y) :
    ‖(∑ j, (μ.real univ*R.weight j) • f (R.node j)) - ∫ θ, f θ ∂μ‖ =
      μ.real univ*‖(∑ j, R.weight j • f (R.node j)) - ∫ θ, f θ ∂samplingProbability μ‖ := by
  rw [← samplingProbability_integral μ f]
  simp only [mul_smul,← Finset.smul_sum,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg measureReal_nonneg]

theorem original_positive_rule_exact {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (μ : Measure Θ) [IsFiniteMeasure μ] {φ : Θ → V} {N : ℕ}
    (R : PositiveMomentRule (samplingProbability μ) φ N) (f : Θ → Y)
    (exactness : ∑ j, R.weight j • f (R.node j) = ∫ θ, f θ ∂samplingProbability μ) :
    ∑ j, (μ.real univ*R.weight j) • f (R.node j) = ∫ θ, f θ ∂μ := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [original_positive_rule_error μ R f,exactness,sub_self,norm_zero,mul_zero]

/-- A zero-mass site contributes no moment, integral, or physical label.
An actual atom is needed only on the positive-mass subset. -/
theorem original_angular_mass_split {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (μ : Measure Θ) [IsFiniteMeasure μ] (f : Θ → Y) :
    (μ = 0 ∧ (∫ θ, f θ ∂μ) = 0) ∨
    (0 < μ.real univ ∧ IsProbabilityMeasure (samplingProbability μ) ∧
      ∫ θ, f θ ∂μ = μ.real univ • (∫ θ, f θ ∂samplingProbability μ)) := by
  by_cases zero : μ.real univ = 0
  · have eq := finiteLaw_zero_mass μ zero
    exact Or.inl ⟨eq,by simp [eq]⟩
  · have pos : 0 < μ.real univ := lt_of_le_of_ne measureReal_nonneg zero.symm
    have nz : μ univ ≠ 0 := by
      intro h
      exact zero (by simp [Measure.real,h])
    exact Or.inr ⟨pos,samplingProbability_univ μ nz,(samplingProbability_integral μ f).symm⟩

section Physical

variable {C M : Type*} {n N : ℕ} [Fintype C] [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
variable (law : C → Measure Θ) [∀ c, IsFiniteMeasure (law c)]
local notation "Sites" => {c : C // 0 < (law c).real univ}

open Classical in
/-- Give the existing B-position constructor the original absolute angular
mass at each active site. Its raw packet stays at the original node;
the square root of mass is taken once by the existing physical position
constructor. Inactive sites do not need an angular representative. -/
theorem restored_spatial_primary_positions (space : C → ℝ) (hs : ∀ c, 0 ≤ space c)
    (moment : C → Θ → V) (R : ∀ c : Sites, PositiveMomentRule (samplingProbability (law c.val)) (moment c.val) N)
    (F : C → GlobalSamplingPrimary Θ n M) :
    let spatial := fun c : Sites ↦ space c.val*(law c.val).real univ
    let selected := fun c : Sites ↦ F c.val
    spatialPrimaryLaw R spatial univ = ENNReal.ofReal (∑ c : Sites, space c.val*(law c.val).real univ) ∧
    (fixedLabelCells (Fintype.card (Sites × Fin N))).positions (spatialPrimaryLaw R spatial) id
      (spatialPrimaryRaw R selected) = spatialPrimaryPositions R spatial selected := by
  intro spatial selected
  have nn (c : Sites) : 0 ≤ spatial c := mul_nonneg (hs c.val) c.property.le
  exact ⟨spatialPrimaryLaw_total R spatial nn,spatialPrimary_indexed_positions R spatial nn selected⟩

end Physical
end AngularMass
end CriticalEmbedding.Endpoint
end
