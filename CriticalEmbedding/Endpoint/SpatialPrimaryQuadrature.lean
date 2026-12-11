import CriticalEmbedding.Endpoint.SpatialPrimaryPolarization
import CriticalEmbedding.Endpoint.SpatialLatticeQuadrature
import CriticalEmbedding.Endpoint.PrimaryCarrierJetBudget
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
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal ENNReal InnerProductSpace
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000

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
  simp only [point,ContinuousMultilinearMap.compContinuousLinearMap_apply] at h
  exact h.symm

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
  simp only [move,ContinuousMultilinearMap.compContinuousLinearMap_apply,dirs] at h
  exact h

end Differentiated

section Whitening

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04 Matrix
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
  have hc : 0 ≤ c := abs_nonneg _
  simp only [moved,integral_smul_measure,ENNReal.toReal_ofReal hc,W.symm_apply_apply] at h
  exact h.symm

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
  apply LinearMap.ext
  intro x
  rfl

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
  rw [nativeDampingSqrt_matrix,euclideanMatrix_det,dampingSqrt_det A hA]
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
  have gaussian : (∫ t : X, Real.exp (-(‖t‖ ^ 2))) =
      Real.pi ^ ((Module.finrank ℝ X : ℝ) / 2) := by
    simpa only [neg_mul, one_mul, div_one] using
      (GaussianFourier.integral_rexp_neg_mul_sq_norm (V := X) (b := (1 : ℝ)) zero_lt_one)
  have move := native_linear_change_integral W (fun y : X ↦ Real.exp (-Q y y))
  change (∫ y : X, Real.exp (-Q y y)) =
    |(LinearMap.det W.toLinearEquiv.toLinearMap)⁻¹| •
      (∫ t : X, Real.exp (-Q (W.symm t) (W.symm t))) at move
  simp_rw [read] at move
  rw [gaussian] at move
  exact move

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
  exact (congrArg (fun u : Y ↦ (intensity*J) • u)
    (native_linear_change_integral (W θ) (fun y : X ↦ velocity θ (center+d • y) y))).trans
      (smul_smul _ _ _)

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
    apply ContinuousLinearEquiv.ext
    funext y
    change nativeDampingSqrt A hA (coord.symm (coord y)) = nativeDampingSqrt A hA y
    exact congrArg (nativeDampingSqrt A hA) (coord.symm_apply_apply y)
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

variable {n k : ℕ} {M «ι» P I : Type*} {S : Type}
  [Fintype «ι»] [Fintype I] [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
local notation "X" => E n
local notation "V" => E (criticalDim n)
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ} {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}

namespace SpatialGaussianFamily

variable (G : SpatialGaussianFamily A I) (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))

/-- The windowed original signed angular integral is globally smooth in
the center and offset together. The continuation can be evaluated
outside the center chart only where its compact multiplier vanishes. -/
theorem windowed_centerAmplitude_smooth (a : I) (t : MeanIntensityField A) (E : G.Coefficients a t)
    (j : ℕ) (χ : X → ℝ) (sc : ContDiff ℝ ∞ χ) (support : tsupport χ ⊆ «D».domain)
    (read : StrongDual ℝ S →L[ℝ] ℂ) :
    ContDiff ℝ ∞ (fun p : X × X ↦ χ p.1 • read ((G.mother pol a).toTaylor.centerAmplitude t j p.2 p.1)) := by
  letI : CompactSpace Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  letI := G.law₀_finite
  let K := Kθ ×ˢ ({(0:ℝ)} ×ˢ E.compactCenters)
  have compact : IsCompact K := G.compactAngle.prod (isCompact_singleton.prod E.compact)
  obtain ⟨c,hc,lower⟩ := E.floor
  let A₀ := GaussianSourcePlan.angularMenu (G.menu a) E.raw E.smooth E.density E.smoothDensity K compact c hc lower
  let T := (G.transport a).symm.toContinuousLinearMap.comp «D».ofNativeSlots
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
  rw [funext eq]
  exact (sc.comp contDiff_fst).smul (read.contDiff.comp smoothH)

/-- Spatial quadrature of the original physical mother's coefficient,
after the same fixed-site observation derivative. The signed source
intensity, angular density, Jacobian and observation transport are
those of the material table read at the center. -/
theorem exists_original_material_quadrature (N : ℕ) :
    ∃ C > 0, ∀ (a : I) (t : MeanIntensityField A) (E : G.Coefficients a t)
      (j : ℕ) (χ : X → ℝ), ContDiff ℝ ∞ χ → ∀ hχ : HasCompactSupport χ,
      tsupport χ ⊆ «D».domain → ∀ (read : StrongDual ℝ S →L[ℝ] ℂ) (r : {s : ℝ // 0<s})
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
  · simp [Measure.measure_univ_eq_zero.mp zero, samplingProbability]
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
  apply Measure.measure_univ_eq_zero.mp
  change (μ univ).toReal = 0 at zero
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ univ), zero, ENNReal.ofReal_zero]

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
  · have pos : 0 < μ.real univ := lt_of_le_of_ne measureReal_nonneg (Ne.symm zero)
    have nz : μ univ ≠ 0 := by
      intro h
      exact zero (by simp [Measure.real,h])
    exact Or.inr ⟨pos,samplingProbability_univ μ nz,(samplingProbability_integral μ f).symm⟩

section Physical

variable {C M : Type*} {n N : ℕ} [Fintype C] [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
variable (law : C → Measure Θ) [∀ c, IsFiniteMeasure (law c)]
local notation "Sites" => {c : C // 0 < (law c).real univ}

private local instance quadratureFinMetric (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i.val : ℝ))
    (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])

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

/-!
## Finite physical quadrature in the original Banach codomain

The finite set tests physical centers in K. Its definition precedes the
codomain, observation point, width and observation derivative order. The
lattice remainder differentiates the moving center as well as the offset.
-/
universe uSpatial

section BanachSites
open GlobalEmbedding.Continuation
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 1000000
variable {n : ℕ} {B : Type uSpatial} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Ix" => Fin n → ℤ
local notation "Pos" => {d : ℝ // 0<d}

/-- Original signed source and original density, in the moving offset variable. -/
def shiftedBanachSource (H : X × X → B) (d : ℝ) (x y : X) : B := H (x-d • y,y)

theorem shiftedBanachSource_compact (H : X × X → B) {K : Set X} (compact : IsCompact K)
    (off : ∀ z∉K,∀ y,H (z,y)=0) {d : ℝ} (hd : d≠0) (x : X) : HasCompactSupport (shiftedBanachSource H d x) := by
  have cont : Continuous (fun z : X => siteOffset d x z) := by
    unfold siteOffset
    fun_prop
  apply HasCompactSupport.intro (compact.image cont)
  intro y hy
  apply off
  intro hz
  apply hy
  exact ⟨x-d • y,hz,by simp [siteOffset,smul_smul,hd]⟩

theorem shiftedBanachSource_original_volume (H : X × X → B) {d : ℝ} (hd : 0<d) (x : X) :
    (∫ y : X,shiftedBanachSource H d x y)=(d^n)⁻¹ • ∫ z : X,H (z,siteOffset d x z) := by
  let f := fun z : X => H (z,siteOffset d x z)
  let g := fun y : X => f (x-y)
  have same (y : X) : g (d • y)=shiftedBanachSource H d x y := by
    change H (x-d • y,siteOffset d x (x-d • y))=H (x-d • y,y)
    simp [siteOffset,smul_smul,hd.ne']
  have h := (Homeomorph.smulOfNeZero d hd.ne' : X ≃ₜ X).toMeasurableEquiv.measurableEmbedding.integral_map
    (μ:=(volume : Measure X)) g
  change (∫ y,g y ∂Measure.map (fun t : X => d • t) volume)=(∫ y,g (d • y)) at h
  simp_rw [same] at h
  rw [Measure.map_addHaar_smul volume hd.ne',integral_smul_measure,ENNReal.toReal_ofReal (abs_nonneg _),
    finrank_euclideanSpace,Fintype.card_fin,abs_of_pos (inv_pos.mpr (pow_pos hd n))] at h
  exact h.symm.trans (congrArg (fun t : B => (d^n)⁻¹ • t) (integral_sub_left_eq_self f volume x))

/-- The exact finite discretization of the shifted Schwartz source. The
same integer indices work for an entire field of multilinear observations. -/
theorem shiftedBanachSource_finite (H : X × X → B) (K : Set X) (compact : IsCompact K)
    (off : ∀ z∉K,∀ y,H (z,y)=0) (r d : Pos) (x : X) :
    (∑' m : Ix,shiftedBanachSource H d x ((d:ℝ)⁻¹ • x+((r:ℝ)/(d:ℝ)) • nativeIntegerPoint m)) =
      ∑ m ∈ physicalLatticeSites K compact r,
        H (physicalLatticeSite (r:ℝ) m,siteOffset d x (physicalLatticeSite (r:ℝ) m)) := by
  have eq (m : Ix) : shiftedBanachSource H d x ((d:ℝ)⁻¹ • x+((r:ℝ)/(d:ℝ)) • nativeIntegerPoint m)=
      H (physicalLatticeSite (r:ℝ) m,siteOffset d x (physicalLatticeSite (r:ℝ) m)) := by
    rw [← siteOffset_grid]
    change H (x-(d:ℝ) • siteOffset d x _,_) = _
    rw [offset_original_site d.property.ne']
  simp_rw [eq]
  apply tsum_eq_sum
  intro m hm
  exact off _ (fun h => hm ((mem_physicalLatticeSites K compact r m).mpr h)) _

/-- A single spatial purchase covers every complete real Banach codomain.
The body K and its actual lattice sites are fixed before the field or
observation x; the integral retains the physical center mass d^(-n) dz. -/
theorem exists_physicalLattice_banach_price (n N : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ (K : Set (E n)) (compact : IsCompact K) (r : Pos),
      let S := physicalLatticeSites K compact r
      ∀ (B : Type uSpatial) [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B],
        ∀ (H : E n × E n → B),ContDiff ℝ ∞ H → (∀ z∉K,∀ y,H (z,y)=0) →
        ∀ d : Pos,(r:ℝ)≤d → ∀ x : E n,
        ‖(((r:ℝ)/(d:ℝ))^n) • (∑ i ∈ S,H (physicalLatticeSite (r:ℝ) i,siteOffset d x (physicalLatticeSite (r:ℝ) i))) -
          ((d:ℝ)^n)⁻¹ • (∫ z,H (z,siteOffset d x z))‖ ≤
          C*((r:ℝ)/(d:ℝ))^N*∑ j ∈ Finset.range (N+n+1+1),∫ y,‖iteratedFDeriv ℝ j (shiftedBanachSource H d x) y‖ := by
  obtain ⟨C,hC,paid⟩ := exists_translated_lattice_quadrature_bound_banach.{uSpatial} n N
  refine ⟨C,hC,?_⟩
  intro K compact r S B _ _ _ H smooth off d small x
  let f := (shiftedBanachSource_compact H compact off d.property.ne' x).toSchwartzMap
    (smooth.comp ((contDiff_const.sub (contDiff_id.const_smul (d:ℝ))).prodMk contDiff_id))
  have h := paid B f ((r:ℝ)/(d:ℝ)) ((d:ℝ)⁻¹ • x) (div_pos r.property d.property) ((div_le_one d.property).2 small)
  change ‖_ • (∑' m,shiftedBanachSource H d x ((d:ℝ)⁻¹ • x+((r:ℝ)/(d:ℝ)) • nativeIntegerPoint m))-
    (∫ y,shiftedBanachSource H d x y)‖ ≤ _ at h
  rw [shiftedBanachSource_finite H K compact off r d x,shiftedBanachSource_original_volume H d.property] at h
  exact h

/-- All directions of the spatial Fréchet derivative, in its multilinear
operator norm. The first variable is the actual center. -/
def frozenSiteTensor (H : X × X → B) (k : ℕ) (p : X × X) : X [×k]→L[ℝ] B :=
  iteratedFDeriv ℝ k (fun u => H (p.1,u)) p.2

theorem frozenSiteTensor_smooth (H : X × X → B) (smooth : ContDiff ℝ ∞ H) (k : ℕ) :
    ContDiff ℝ ∞ (frozenSiteTensor H k) := spatial_slice_jet_smooth H smooth k

theorem frozenSiteTensor_off (H : X × X → B) (k : ℕ) (K : Set X)
    (off : ∀ z∉K,∀ y,H (z,y)=0) : ∀ z∉K,∀ y,frozenSiteTensor H k (z,y)=0 := by
  intro z hz y
  have same : (fun t => H (z,t))=fun _ => 0 := funext (off z hz)
  simp only [frozenSiteTensor,same,iteratedFDeriv_fun_zero,Pi.zero_apply]

/-- Convert to the full physical derivative before sampling, preserving
every slot and the physical d^k scale. -/
theorem frozenSiteTensor_physical (H : X × X → B) (d : Pos) (k : ℕ) (z x : X) :
    ((d:ℝ)^k) • iteratedFDeriv ℝ k (fun y => H (z,siteOffset d y z)) x=
      frozenSiteTensor H k (z,siteOffset d x z) := by
  let f := fun u => H (z,u)
  let g := f ∘ slowDilation («D»:=X) (d:ℝ)⁻¹ (inv_ne_zero d.property.ne')
  change (d:ℝ)^k • iteratedFDeriv ℝ k (fun y => g (y-z)) x=_
  rw [iteratedFDeriv_comp_sub (𝕜:=ℝ),show iteratedFDeriv ℝ k g (x-z)=
    (d:ℝ)⁻¹^k • iteratedFDeriv ℝ k f ((d:ℝ)⁻¹ • (x-z)) from
    iteratedFDeriv_slowDilation f _ _ _ _,smul_smul,← mul_pow,mul_inv_cancel₀ d.property.ne',one_pow,one_smul] <;> rfl

private def frozenTensorPull (k : ℕ) :
    ((X × X) [×k]→L[ℝ] B) →L[ℝ] (X [×k]→L[ℝ] B) :=
  ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin k => ContinuousLinearMap.inr ℝ X X)

private theorem frozenTensorPull_norm (k : ℕ) : ‖frozenTensorPull (n:=n) (B:=B) k‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  have inc : ‖ContinuousLinearMap.inr ℝ X X‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    simp [Prod.norm_def]
  have h := f.norm_compContinuousLinearMap_le (fun _ : Fin k => ContinuousLinearMap.inr ℝ X X)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  exact h.trans (by rw [one_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) inc))

theorem frozenSiteTensor_eq_pull (H : X × X → B) (smooth : ContDiff ℝ ∞ H) (k : ℕ) :
    frozenSiteTensor H k=frozenTensorPull k ∘ iteratedFDeriv ℝ k H := by
  funext p
  let b : X × X := (p.1,0)
  let L := ContinuousLinearMap.inr ℝ X X
  have move (y : X) : b+L y=(p.1,y) := by simp [b,L]
  have eq := material_affine_slice_jet H smooth b L p.2 k
  simp only [move,Prod.mk.eta] at eq
  exact eq

/-- The native L¹ integrand is the pullback along the true radius-twisted
diagonal (-d*u,u). In particular center derivatives are charged in the
same Banach norm as the original tensor. -/
theorem movingSiteTensor_raw_bound (H : X × X → B) (smooth : ContDiff ℝ ∞ H)
    (d : Pos) (x y : X) (k j : ℕ) :
    ‖iteratedFDeriv ℝ j (shiftedBanachSource (frozenSiteTensor H k) d x) y‖ ≤
      (max 1 (d:ℝ))^j*‖iteratedFDeriv ℝ (j+k) H (x-(d:ℝ) • y,y)‖ := by
  let L := ((-(d:ℝ)) • ContinuousLinearMap.id ℝ X).prod (ContinuousLinearMap.id ℝ X)
  let b : X × X := (x,0)
  have shift (u : X) : b+L u=(x-(d:ℝ) • u,u) := by simp [L,b,sub_eq_add_neg]
  have nL : ‖L‖≤max 1 (d:ℝ) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans (le_max_left ..))
    intro u
    change ‖((-(d:ℝ)) • u,u)‖≤_
    rw [Prod.norm_def,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos d.property]
    exact max_le (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
      (le_mul_of_one_le_left (norm_nonneg _) (le_max_left ..))
  let Q := frozenSiteTensor H k
  have sq := frozenSiteTensor_smooth H smooth k
  have slice := material_affine_slice_jet Q sq b L y j
  simp only [shift] at slice
  change ‖iteratedFDeriv ℝ j (fun u => Q (x-(d:ℝ) • u,u)) y‖≤_
  rw [slice]
  apply ((iteratedFDeriv ℝ j Q (x-(d:ℝ) • y,y)).norm_compContinuousLinearMap_le _).trans
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [mul_comm ((max 1 (d:ℝ))^j)]
  apply mul_le_mul _ (pow_le_pow_left₀ (norm_nonneg _) nL _) (pow_nonneg (norm_nonneg _) _)
    (norm_nonneg _)
  change ‖iteratedFDeriv ℝ j (frozenSiteTensor H k) _‖≤_
  rw [frozenSiteTensor_eq_pull H smooth]
  have st := smooth.iteratedFDeriv_right (m:=∞) (i:=k) (by simp)
  apply ((frozenTensorPull k).norm_iteratedFDeriv_comp_left st.contDiffAt (by simp)).trans
  rw [material_jet_tower_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) (frozenTensorPull_norm k)

private def centerVolume (K : Set X) : Measure K := Measure.comap Subtype.val volume

private theorem centerVolume_finite (K : Set X) (compact : IsCompact K) :
    IsFiniteMeasure (centerVolume K) := by
  constructor
  rw [centerVolume,comap_subtype_coe_apply compact.measurableSet,Set.image_univ,Subtype.range_coe]
  exact compact.measure_lt_top

private theorem centerVolume_integral (K : Set X) (compact : IsCompact K) (f : X → B)
    (off : ∀ z∉K,f z=0) : (∫ z : K,f z ∂centerVolume K)=∫ z,f z := by
  rw [centerVolume,integral_subtype_comap compact.measurableSet f]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero off

private def centerObservation (K : Set X) (k : ℕ) (F : X × X → B) (smooth : ContDiff ℝ ∞ F) :
    NativeMeanObservation K X B k where
  domain := univ
  openDomain := isOpen_univ
  window := ∅
  compact := isCompact_empty
  inside := empty_subset _
  field := fun z x => F (z.val,x)
  regular := fun _ => (smooth.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
  joint := fun j _ => ((spatial_slice_jet_continuous F smooth j).comp
    ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)).continuousOn

/-- Differentiation of the original center measure with no direction
evaluation. Compact support is required in the center alone. -/
theorem compact_center_integral_jet (K : Set X) (compact : IsCompact K) (F : X × X → B)
    (smooth : ContDiff ℝ ∞ F) (off : ∀ z∉K,∀ x,F (z,x)=0) :
    ContDiff ℝ ∞ (fun x => ∫ z : X,F (z,x)) ∧
      ∀ k x,iteratedFDeriv ℝ k (fun q => ∫ z : X,F (z,q)) x=
        ∫ z : X,iteratedFDeriv ℝ k (fun q => F (z,q)) x := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  letI : IsFiniteMeasure (centerVolume K) := centerVolume_finite K compact
  have mean (k : ℕ) : (centerObservation K k F smooth).mean (centerVolume K)=fun x => ∫ z : X,F (z,x) := by
    funext x
    exact centerVolume_integral K compact _ (fun z hz => off z hz x)
  constructor
  · apply contDiff_infty.mpr
    intro k
    rw [← mean k]
    exact contDiffOn_univ.mp ((centerObservation K k F smooth).mean_regular (centerVolume K))
  · intro k x
    rw [← mean k,(centerObservation K k F smooth).mean_jet (centerVolume K) k (by omega) (show x∈univ from mem_univ _)]
    change (∫ z : K, frozenSiteTensor F k (z.val,x) ∂centerVolume K) =
      ∫ z : X, frozenSiteTensor F k (z,x)
    exact centerVolume_integral K compact (fun z : X => frozenSiteTensor F k (z,x))
      (fun z hz => frozenSiteTensor_off F k K off z hz x)

/-- The original finite lattice difference as a function of the point
of observation. Both physical Jacobians are explicit. -/
def physicalLatticeError (S : Finset Ix) (r d : ℝ) (H : X × X → B) (x : X) : B :=
  (r/d)^n • (∑ m ∈ S,H (physicalLatticeSite r m,siteOffset d x (physicalLatticeSite r m))) -
    (d^n)⁻¹ • (∫ z : X,H (z,siteOffset d x z))

/-- The exact scaling of the differentiated finite sum and original
center integral. The identical S works for each observer order. -/
theorem physicalLatticeError_jet (K : Set X) (compact : IsCompact K) (H : X × X → B)
    (smooth : ContDiff ℝ ∞ H) (off : ∀ z∉K,∀ y,H (z,y)=0)
    (S : Finset Ix) (r : ℝ) (d : Pos) (k : ℕ) (x : X) :
    iteratedFDeriv ℝ k (physicalLatticeError S r d H) x=
      ((d:ℝ)^k)⁻¹ • physicalLatticeError S r d (frozenSiteTensor H k) x := by
  let F := fun p : X × X => H (p.1,siteOffset d p.2 p.1)
  have sf : ContDiff ℝ ∞ F := smooth.comp
    (contDiff_fst.prodMk ((contDiff_snd.sub contDiff_fst).const_smul (d:ℝ)⁻¹))
  have row (z : X) : ContDiff ℝ ∞ (fun q => F (z,q)) := sf.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨si,jet⟩ := compact_center_integral_jet K compact F sf (fun z hz q => off z hz _)
  have sumSmooth : ContDiff ℝ ∞ (fun q => ∑ m ∈ S,F (physicalLatticeSite r m,q)) :=
    ContDiff.sum (fun m _ => row _)
  have cell (z : X) : iteratedFDeriv ℝ k (fun q => F (z,q)) x=
      ((d:ℝ)^k)⁻¹ • frozenSiteTensor H k (z,siteOffset d x z) := by
    rw [← frozenSiteTensor_physical H d k z x,smul_smul,inv_mul_cancel₀ (pow_ne_zero k d.property.ne'),one_smul]
  change iteratedFDeriv ℝ k (fun q => (r/(d:ℝ))^n • (∑ m ∈ S,F (physicalLatticeSite r m,q))-
    ((d:ℝ)^n)⁻¹ • (∫ z : X,F (z,q))) x=_
  have split := iteratedFDeriv_sub_apply (i:=k) (x:=x)
    ((sumSmooth.const_smul ((r/(d:ℝ))^n)).contDiffAt.of_le (by simp))
    ((si.const_smul (((d:ℝ)^n)⁻¹)).contDiffAt.of_le (by simp))
  change iteratedFDeriv ℝ k (fun q => (r/(d:ℝ))^n • (∑ m ∈ S,F (physicalLatticeSite r m,q))-
    ((d:ℝ)^n)⁻¹ • (∫ z : X,F (z,q))) x=_ at split
  rw [split,iteratedFDeriv_const_smul_apply' (sumSmooth.contDiffAt.of_le (by simp)),
    iteratedFDeriv_const_smul_apply' (si.contDiffAt.of_le (by simp)),
    iteratedFDeriv_fun_sum_apply (fun m _ => (row _).contDiffAt.of_le (by simp)),jet]
  simp_rw [cell]
  rw [← Finset.smul_sum,integral_smul,physicalLatticeError,smul_sub,smul_comm ((d:ℝ)^k)⁻¹ ((r/(d:ℝ))^n),
    smul_comm ((d:ℝ)^k)⁻¹ ((d:ℝ)^n)⁻¹]

/-- One preselected Banach quadrature constant pays the full Fréchet
error over the whole physical center set. Its seminorms are the true
mixed center and offset derivatives of the source. -/
theorem exists_physicalLattice_fullJet_price (n N : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ (K : Set (E n)) (compact : IsCompact K) (r : Pos),
      let S := physicalLatticeSites K compact r
      ∀ (B : Type uSpatial) [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B],
      ∀ (H : E n × E n → B),ContDiff ℝ ∞ H → (∀ z∉K,∀ y,H (z,y)=0) →
      ∀ d : Pos,(r:ℝ)≤d → ∀ v ≥ (0:ℝ),∀ k x,
      v^k*‖iteratedFDeriv ℝ k (physicalLatticeError S r d H) x‖ ≤
        (v/(d:ℝ))^k*(C*((r:ℝ)/(d:ℝ))^N)*
        ∑ j ∈ Finset.range (N+n+1+1),∫ y,‖iteratedFDeriv ℝ j (shiftedBanachSource (frozenSiteTensor H k) d x) y‖ := by
  obtain ⟨C,hC,buy⟩ := exists_physicalLattice_banach_price.{uSpatial} n N
  refine ⟨C,hC,?_⟩
  intro K compact r S B _ _ _ H smooth off d small v hv k x
  have h := buy K compact r ((E n) [×k]→L[ℝ] B) (frozenSiteTensor H k) (frozenSiteTensor_smooth H smooth k)
    (frozenSiteTensor_off H k K off) d small x
  change ‖physicalLatticeError S r d (frozenSiteTensor H k) x‖≤_ at h
  rw [physicalLatticeError_jet K compact H smooth off,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg d.property.le _)),← mul_assoc,← div_eq_mul_inv,← div_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (pow_nonneg (div_nonneg hv d.property.le) _)

/-- A majorant for joint material derivatives, before restriction to the
diagonal, pays the actual finite error. For d≤1 its affine pullback has
operator norm at most one in the product norm. -/
theorem exists_physicalLattice_mixed_price (n N : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ (K : Set (E n)) (compact : IsCompact K) (r : Pos),
      let S := physicalLatticeSites K compact r
      ∀ (B : Type uSpatial) [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B],
      ∀ (H : E n × E n → B),ContDiff ℝ ∞ H → (∀ z∉K,∀ y,H (z,y)=0) →
      ∀ (J : ℕ) (g : E n → ℝ),Integrable g →
      (∀ z y,∀ k ≤ J+N+n+1,‖iteratedFDeriv ℝ k H (z,y)‖≤g y) →
      ∀ d : Pos,(r:ℝ)≤d → (d:ℝ)≤1 → ∀ v ≥ (0:ℝ),∀ k≤J,∀ x,
      v^k*‖iteratedFDeriv ℝ k (physicalLatticeError S r d H) x‖ ≤
        (v/(d:ℝ))^k*(C*((r:ℝ)/(d:ℝ))^N)*((N+n+1+1:ℕ):ℝ)*(∫ y,g y) := by
  obtain ⟨C,hC,buy⟩ := exists_physicalLattice_fullJet_price.{uSpatial} n N
  refine ⟨C,hC,?_⟩
  intro K compact r S B _ _ _ H smooth off J g int raw d small d1 v hv k hk x
  have h := buy K compact r B H smooth off d small v hv k x
  apply h.trans
  rw [mul_assoc ((v/(d:ℝ))^k*(C*((r:ℝ)/(d:ℝ))^N))]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg (div_nonneg hv d.property.le) _)
    (mul_nonneg hC.le (pow_nonneg (div_nonneg r.property.le d.property.le) _)))
  calc
    _ ≤ ∑ _j ∈ Finset.range (N+n+1+1),∫ y,g y := by
      apply Finset.sum_le_sum
      intro j hj
      apply integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) int
      apply ae_of_all
      intro y
      have bound := movingSiteTensor_raw_bound H smooth d x y k j
      rw [max_eq_left d1,one_pow,one_mul] at bound
      exact bound.trans (raw _ _ _ (by have := Finset.mem_range.mp hj; omega))
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

end BanachSites

section CenterCutoff

variable {n : ℕ} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
local notation "X" => E n

/-- Purchase the derivative of the center cutoff on its literal support
in the whole (center,offset) product. -/
theorem exists_center_cutoff_product_price (χ : X → ℝ) (compact : HasCompactSupport χ)
    (smooth : ContDiff ℝ ∞ χ) (N : ℕ) :
    ∃ C ≥ (0:ℝ),∀ (F : X × X → B),ContDiff ℝ ∞ F →
      ∀ (g : X → ℝ),(∀ y,0≤g y) →
      (∀ z∈tsupport χ,∀ y,∀ j≤N,‖iteratedFDeriv ℝ j F (z,y)‖≤g y) →
      ∀ z y,∀ j≤N,‖iteratedFDeriv ℝ j (fun p : X × X => χ p.1 • F p) (z,y)‖≤C*g y := by
  obtain ⟨c,all⟩ := growingPrimary_cutoff_price χ compact smooth N
  have allχ (z : X) (i : ℕ) (hi : i≤N) : ‖iteratedFDeriv ℝ i χ z‖≤c := by
    have h := (all 1 (by simp) univ).budget.2.2 i hi z (mem_univ _)
    simpa only [one_pow,one_mul,one_smul] using h
  let L := ContinuousLinearMap.fst ℝ X X
  have normL : ‖L‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun p => by
      change ‖p.1‖ ≤ (1 : ℝ) * ‖p‖
      simpa only [one_mul] using norm_fst_le p)
  have pull (p : X × X) (i : ℕ) (hi : i≤N) : ‖iteratedFDeriv ℝ i (fun q : X × X => χ q.1) p‖≤c := by
    have h := material_affine_slice_bound χ smooth 0 L normL p i
    simp only [zero_add] at h
    exact h.trans (allχ p.1 i hi)
  refine ⟨(2:ℝ)^N*c,by positivity,?_⟩
  intro F sf g hg paid z y j hj
  by_cases hz : z∈tsupport χ
  · have prod := norm_iteratedFDerivWithin_smul_le (smooth.comp contDiff_fst).contDiffOn sf.contDiffOn
      isOpen_univ.uniqueDiffOn (mem_univ (z,y)) (n:=j) (by simp)
    simp only [iteratedFDerivWithin_univ] at prod
    apply prod.trans
    calc
      _ ≤ ∑ i ∈ Finset.range (j+1),(j.choose i:ℝ)*(c:ℝ)*g y := by
        apply Finset.sum_le_sum
        intro i hi
        have bound : i≤j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (pull (z,y) i (bound.trans hj)) (Nat.cast_nonneg _))
          (paid z hz y _ ((Nat.sub_le ..).trans hj)) (norm_nonneg _) (by positivity)
      _ = (2:ℝ)^j*(c:ℝ)*g y := by
        rw [← Finset.sum_mul,← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hj) c.property) (hg y)
  · have «near» : (fun p : X × X => χ p.1 • F p)=ᶠ[𝓝 (z,y)] (0 : X × X → B) := by
      have U := (isClosed_tsupport χ).isOpen_compl.preimage (continuous_fst : Continuous (Prod.fst : X × X → X))
      filter_upwards [U.mem_nhds (show (z,y)∈Prod.fst ⁻¹' (tsupport χ)ᶜ from hz)] with q hq
      simp [image_eq_zero_of_notMem_tsupport (show q.1∉tsupport χ from hq)]
    rw [(«near».iteratedFDeriv ℝ j).eq_of_nhds]
    change ‖iteratedFDeriv ℝ j (fun _ : X × X => (0 : B)) (z,y)‖ ≤ _
    rw [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    exact mul_nonneg (by positivity) (hg y)

end CenterCutoff

section OriginalTensor

variable {n k : ℕ} {M «ι» P I : Type*} {S : Type}
  [Fintype «ι»] [Fintype I] [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "Cov" => StrongDual ℝ S
local notation "Pos" => {r:ℝ // 0<r}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 1600000
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ} {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}

namespace SpatialGaussianFamily

variable (G : SpatialGaussianFamily A I) (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))

/-- The complete covector from the original angular law. The compact
center multiplier is on the whole integral. -/
def windowedOriginalTensor (a : I) (t : MeanIntensityField A) (j : ℕ) (χ : X → ℝ)
    (p : X × X) : Cov :=
  χ p.1 • (G.mother pol a).toTaylor.centerAmplitude t j p.2 p.1

/-- Charge the partition to the signed density at the sampling center.
No derivative in the observation variable acts on this scalar. -/
def centerWindowIntensity (χ : X → ℝ) (t : MeanIntensityField A) : MeanIntensityField A :=
  fun z b l ↦ χ z.val * t z b l

/-- The very same angular realization, with the window inside the
center derivative. Its compact center set and buffer are unchanged. -/
def centerWindowCoefficients (a : I) (t : MeanIntensityField A) (E : G.Coefficients a t)
    (χ : X → ℝ) (sc : ContDiff ℝ ∞ χ) : G.Coefficients a (centerWindowIntensity χ t) where
  buffer := E.buffer
  openBuffer := E.openBuffer
  centers := E.centers
  inside := E.inside
  placed := E.placed
  raw := E.raw
  smooth := E.smooth
  marks := E.marks
  density := fun p ↦ χ p.2.2 * E.density p
  smoothDensity := (sc.comp (contDiff_snd.comp contDiff_snd)).mul E.smoothDensity
  certified := by
    intro z hz θ
    rw [E.certified z hz θ]
    simp only [centerWindowIntensity, mul_assoc]
  compactCenters := E.compactCenters
  compact := E.compact
  contains := E.contains
  definite := E.definite

theorem centerWindow_operator_zero (t : MeanIntensityField A) (χ : X → ℝ) (z : «D».domain) :
    (G.table pol).operator 0 (centerWindowIntensity χ t) z =
      χ z.val • (G.table pol).operator 0 t z := by
  rw [MaterialPrimaryTable.operator_zero, MaterialPrimaryTable.operator_zero]
  simp only [leadingMeanField, PhysicalMeanCover.leading, PhysicalMeanMenu.fullMean,
    centerWindowIntensity, Finset.smul_sum, smul_smul]

theorem centerWindow_amplitude (a : I) (t : MeanIntensityField A) (χ : X → ℝ)
    (j : ℕ) (y z : X) :
    (G.mother pol a).toTaylor.centerAmplitude (centerWindowIntensity χ t) j y z =
      G.windowedOriginalTensor pol a t j χ (z,y) := by
  let L := G.mother pol a
  have factor : L.siteIntensity (centerWindowIntensity χ t) z = χ z * L.siteIntensity t z := by
    by_cases hz : z ∈ «D».domain
    · exact (G.mother_intensity pol a ⟨z,hz⟩ (centerWindowIntensity χ t)).trans
        (congrArg (fun b ↦ χ z * b) (G.mother_intensity pol a ⟨z,hz⟩ t).symm)
    · have inactive : L.site z = none := by
        change spatialMaterialName G.labels a z = none
        rw [spatialMaterialName, dif_neg hz]
      simp only [MaterialPrimarySource.siteIntensity, inactive, mul_zero]
  change (L.siteIntensity (centerWindowIntensity χ t) z * L.centerJacobian z) •
    (∫ θ, L.kernelCoefficient j z y θ ∂L.siteLaw z) =
    χ z • ((L.siteIntensity t z * L.centerJacobian z) •
      (∫ θ, L.kernelCoefficient j z y θ ∂L.siteLaw z))
  rw [factor, mul_assoc, smul_smul]

/-- Every center derivative, including the terms differentiating χ,
is taken before the offset is integrated or the covector transported. -/
theorem centerWindow_nativeReading (a : I) (t : MeanIntensityField A) (χ : X → ℝ)
    (j r : ℕ) (y z : X) :
    G.nativeReading pol a (centerWindowIntensity χ t) j r y z =
      (G.transport a) (((r.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ r
        (fun x ↦ G.windowedOriginalTensor pol a t j χ (x,y)) z (fun _ ↦ -y)) := by
  have eq : (G.mother pol a).toTaylor.centerAmplitude (centerWindowIntensity χ t) j y =
      fun x ↦ G.windowedOriginalTensor pol a t j χ (x,y) :=
    funext (G.centerWindow_amplitude pol a t χ j y)
  rw [← eq]
  rfl

/-- Vanishing is a germ assertion in the center variable. It holds in
all grades, even when the unweighted density is nonzero at that center. -/
theorem centerWindow_operator_off (t : MeanIntensityField A) (χ : X → ℝ)
    (sc : ContDiff ℝ ∞ χ) (q : ℕ) (z : «D».domain) (hz : z.val ∉ tsupport χ) :
    (G.table pol).operator q (centerWindowIntensity χ t) z = 0 := by
  let T := centerWindowIntensity χ t
  have dead (a : I) (j r : ℕ) (y : X) : G.nativeReading pol a T j r y z.val = 0 := by
    have germ : (fun x ↦ G.windowedOriginalTensor pol a t j χ (x,y)) =ᶠ[𝓝 z.val] fun _ ↦ 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with x hx
      change χ x = 0 at hx
      simp only [windowedOriginalTensor, hx, zero_smul]
    change G.nativeReading pol a (centerWindowIntensity χ t) j r y z.val = 0
    rw [G.centerWindow_nativeReading pol a t χ,
      (germ.iteratedFDeriv ℝ r).eq_of_nhds, iteratedFDeriv_fun_zero]
    simp
  have integrable : (G.table pol).NativeTermsIntegrable volume T q z := by
    intro i l j
    let a := (G.labels z).symm ⟨i,l⟩
    change Integrable (fun y ↦ G.nativeReading pol a T j.val (q-j.val) y z.val)
    simp only [dead]
    exact integrable_zero X Cov volume
  have vanish (y : X) : (G.table pol).operatorIntegrand T q z y = 0 := by
    rw [G.operatorIntegrand_eq pol z T q]
    simp [dead]
  change (G.table pol).operator q T z = 0
  rw [(G.table pol).operator_eq_integral T q z (G.table_native pol z) integrable]
  simp [vanish]

/-- Derive a global integrable envelope for every joint derivative from
the compact menu of polynomial marks, the true density and the finite
angular law. The same bound covers the transition where χ vanishes. -/
theorem exists_windowedOriginalTensor_mixed_rows (a : I) (t : MeanIntensityField A)
    (E : G.Coefficients a t) (j N : ℕ) (χ : X → ℝ) (sc : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (support : tsupport χ ⊆ «D».domain) :
    let F₀ := G.windowedOriginalTensor pol a t j χ
    ContDiff ℝ ∞ F₀ ∧ (∀ z∉tsupport χ,∀ y,F₀ (z,y)=0) ∧
    ∃ c > (0:ℝ),∃ A ≥ (0:ℝ),∀ z y,∀ q≤N,
      ‖iteratedFDeriv ℝ q F₀ (z,y)‖≤A*Real.exp (-c*‖y‖^2) := by
  intro F₀
  letI : CompactSpace Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  letI := G.law₀_finite
  let K := Kθ ×ˢ ({(0:ℝ)} ×ˢ E.compactCenters)
  have compact : IsCompact K := G.compactAngle.prod (isCompact_singleton.prod E.compact)
  obtain ⟨c,hc,floor⟩ := E.floor
  let M₀ := GaussianSourcePlan.angularMenu (G.menu a) E.raw E.smooth E.density E.smoothDensity K compact c hc floor
  let T := (G.transport a).symm.toContinuousLinearMap.comp «D».ofNativeSlots
  let full := gaussianTensorRead T M₀
  let coeff := materialWidthCoefficient j full
  let H := angularIntegral G.law₀ ((↑) : Kθ → P) coeff
  have sf := gaussianTensorRead_smooth T M₀
  have sq := materialWidthCoefficient_smooth j full sf
  have sh := angularIntegral_smooth G.law₀ ((↑) : Kθ → P) continuous_subtype_val coeff sq
  have equal : F₀=fun p : X × X => χ p.1 • H p := by
    funext p
    by_cases zero : χ p.1=0
    · simp [F₀,windowedOriginalTensor,zero]
    have inside := support (subset_tsupport χ (show p.1∈Function.support χ from zero))
    exact congrArg (fun u : Cov => χ p.1 • u)
      (GaussianSourcePlan.material_centerAmplitude_eq E.smooth E.smoothDensity K compact c hc floor E.openBuffer
        (E.realization (pol:=pol)) j p.1 p.2 (E.centers _ inside) (Or.inl MeasurableEmbedding.id))
  rw [equal]
  refine ⟨(sc.comp contDiff_fst).smul sh,fun z hz y => by simp [image_eq_zero_of_notMem_tsupport hz],?_⟩
  obtain ⟨B,hB,raw⟩ := gaussianTensorRead_price T M₀ (G.menu a).plateau (N+j)
  let a₀ := ‖widthCoefficientMap (P:=P) (n:=n) (B:=Cov) j‖*B
  let b₀ := a₀*G.law₀.real univ
  have hop : 0 ≤ ‖widthCoefficientMap (P:=P) (n:=n) (B:=Cov) j‖ :=
    norm_nonneg (widthCoefficientMap (P:=P) (n:=n) (B:=Cov) j)
  have hb : 0≤b₀ := mul_nonneg (mul_nonneg hop hB) measureReal_nonneg
  let g := fun y : X => b₀*Real.exp (-(c/2)*‖y‖^2)
  have hh (z : X) (hz : z∈tsupport χ) (y : X) (q : ℕ) (hq : q≤N) :
      ‖iteratedFDeriv ℝ q H (z,y)‖≤g y := by
    have each (θ : Kθ) : ‖iteratedFDeriv ℝ q coeff ((θ.val,z),y)‖≤a₀*Real.exp (-(c/2)*‖y‖^2) := by
      apply (materialWidthCoefficient_price j q full sf _).trans
      have h := raw (θ.val,((0:ℝ),z)) ⟨θ.property,by simp,E.contains (support hz)⟩ y (q+j) (by omega)
      exact (mul_le_mul_of_nonneg_left h hop).trans_eq (mul_assoc _ _ _).symm
    have h := angularIntegral_jet_price G.law₀ ((↑) : Kθ → P) continuous_subtype_val coeff sq
      (z,y) q (ae_of_all _ each)
    simpa only [g,b₀,mul_right_comm] using h
  obtain ⟨b,hb',pay⟩ := exists_center_cutoff_product_price (B:=Cov) χ hcχ sc N
  refine ⟨c/2,half_pos hc,b*b₀,mul_nonneg hb' hb,?_⟩
  intro z y q hq
  exact (pay H sh g (fun _ => mul_nonneg hb (Real.exp_pos _).le) hh z y q hq).trans_eq
    (mul_assoc b b₀ _).symm

/-- The roots of the Gaussian price and of the center quadrature are
selected before the lattice and the observation widths. All tensor slots
use one operator norm. The price of the spatial quadrature introduces
no coordinate-count factor. -/
theorem exists_original_tensor_lattice_error (N J : ℕ) :
    ∃ C > (0:ℝ),∀ (a : I) (t : MeanIntensityField A) (E : G.Coefficients a t)
      (j : ℕ) (χ : X → ℝ),ContDiff ℝ ∞ χ → ∀ compact : HasCompactSupport χ,tsupport χ ⊆ «D».domain →
      ∃ c > (0:ℝ),∃ M ≥ (0:ℝ),
      ∀ r : Pos,let S₀ := physicalLatticeSites (tsupport χ) compact r
      ∀ d : Pos,(r:ℝ)≤d → (d:ℝ)≤1 → ∀ v ≥ (0:ℝ),∀ q≤J,∀ x,
      v^q*‖iteratedFDeriv ℝ q (physicalLatticeError S₀ r d (G.windowedOriginalTensor pol a t j χ)) x‖≤
        (v/(d:ℝ))^q*(C*((r:ℝ)/(d:ℝ))^N)*((N+n+1+1:ℕ):ℝ)*
          (M*∫ y : X,Real.exp (-c*‖y‖^2)) := by
  obtain ⟨C,hC,all⟩ := exists_physicalLattice_mixed_price.{0} n N
  refine ⟨C,hC,?_⟩
  intro a t E j χ sc compact support
  obtain ⟨smooth,off,c,hc,M,hM,jets⟩ := G.exists_windowedOriginalTensor_mixed_rows pol a t E j (J+N+n+1) χ sc compact support
  refine ⟨c,hc,M,hM,?_⟩
  intro r S₀ d small d₁ v hv q hq x
  let g := fun y : X => M*Real.exp (-c*‖y‖^2)
  have h := all (tsupport χ) compact r Cov (G.windowedOriginalTensor pol a t j χ) smooth off J g
    ((integrable_floor_gaussian n hc).const_mul M) jets d small d₁ v hv q hq x
  simpa only [g,integral_const_mul] using h

end SpatialGaussianFamily
end OriginalTensor

section PhysicalFields

variable {n : ℕ} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
local notation "X" => E n
local notation "Ix" => Fin n → ℤ
local notation "Pos" => {r : ℝ // 0<r}
open PrimaryGaussianTransport
open scoped Matrix MatrixOrder ComplexOrder

/-- Rewrite a physical two-point field in offset variables without
removing the varying center from either argument. -/
def physicalSourceInOffsets (χ : X → ℝ) (d : ℝ) (f : X × X → B) (p : X × X) : B :=
  χ p.1 • f (p.1,p.1+d • p.2)

theorem physicalSourceInOffsets_at_site (χ : X → ℝ) (d : Pos) (f : X × X → B) (z x : X) :
    physicalSourceInOffsets χ d f (z,siteOffset d x z)=χ z • f (z,x) := by
  simp [physicalSourceInOffsets,siteOffset,smul_smul,d.property.ne']

theorem physicalSourceInOffsets_smooth (χ : X → ℝ) (sc : ContDiff ℝ ∞ χ) (d : ℝ)
    (f : X × X → B) (sf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (physicalSourceInOffsets χ d f) :=
  (sc.comp contDiff_fst).smul (sf.comp (contDiff_fst.prodMk (contDiff_fst.add (contDiff_snd.const_smul d))))

/-- The tensor sampled by the quadrature is the complete observer jet
of the physical field at the very same center used by the cutoff. -/
theorem physicalSourceInOffsets_tensor (χ : X → ℝ) (d : Pos) (f : X × X → B)
    (sf : ∀ z,ContDiff ℝ ∞ (fun x => f (z,x))) (k : ℕ) (z x : X) :
    frozenSiteTensor (physicalSourceInOffsets χ d f) k (z,siteOffset d x z)=
      ((d:ℝ)^k*χ z) • iteratedFDeriv ℝ k (fun y => f (z,y)) x := by
  rw [← frozenSiteTensor_physical _ d k z x]
  simp_rw [physicalSourceInOffsets_at_site]
  rw [iteratedFDeriv_const_smul_apply' ((sf z).contDiffAt.of_le (by simp)),smul_smul]

/-- Along the actual moving offset, the observer is x while the material
center moves with velocity -d*u. This also covers derivatives of chart
density, the center cutoff, and the coefficients stored at each center. -/
theorem shifted_physicalSourceInOffsets_tensor (χ : X → ℝ) (d : Pos) (f : X × X → B)
    (sf : ∀ z,ContDiff ℝ ∞ (fun x => f (z,x))) (k : ℕ) (x y : X) :
    shiftedBanachSource (frozenSiteTensor (physicalSourceInOffsets χ d f) k) d x y=
      ((d:ℝ)^k*χ (x-(d:ℝ) • y)) • iteratedFDeriv ℝ k (fun q => f (x-(d:ℝ) • y,q)) x := by
  have e : siteOffset d x (x-(d:ℝ) • y)=y := by simp [siteOffset,smul_smul,d.property.ne']
  simpa only [shiftedBanachSource,e] using physicalSourceInOffsets_tensor χ d f sf k (x-(d:ℝ) • y) x

/-- The quadrature tests derivatives of the full weighted observer
tensor as a function of the physical center. The precise factor d^j
comes from moving along -d times the identity. -/
theorem moving_physicalSource_tensor_norm (χ : X → ℝ) (d : Pos) (f : X × X → B)
    (sc : ContDiff ℝ ∞ χ) (smooth : ContDiff ℝ ∞ f) (k j : ℕ) (x y : X) :
    ‖iteratedFDeriv ℝ j (shiftedBanachSource (frozenSiteTensor (physicalSourceInOffsets χ d f) k) d x) y‖=
      (d:ℝ)^(j+k)*‖iteratedFDeriv ℝ j (fun z => χ z • iteratedFDeriv ℝ k (fun q => f (z,q)) x)
        (x-(d:ℝ) • y)‖ := by
  let F := fun z : X => χ z • iteratedFDeriv ℝ k (fun q => f (z,q)) x
  let g := fun z : X => (d:ℝ)^k • F (x+z)
  have sf (z : X) : ContDiff ℝ ∞ (fun q => f (z,q)) := smooth.comp (contDiff_const.prodMk contDiff_id)
  have sF : ContDiff ℝ ∞ F := sc.smul ((frozenSiteTensor_smooth f smooth k).comp (contDiff_id.prodMk contDiff_const))
  have sG : ContDiff ℝ ∞ (fun z : X => F (x+z)) := sF.comp (contDiff_const.add contDiff_id)
  have eq : shiftedBanachSource (frozenSiteTensor (physicalSourceInOffsets χ d f) k) d x=
      g ∘ GlobalEmbedding.Continuation.slowDilation («D»:=X) (-(d:ℝ)) (neg_ne_zero.mpr d.property.ne') := by
    funext u
    rw [shifted_physicalSourceInOffsets_tensor χ d f sf]
    simp only [g,F,Function.comp_apply,GlobalEmbedding.Continuation.slowDilation_apply,neg_smul,sub_eq_add_neg,smul_smul]
  rw [eq,GlobalEmbedding.Continuation.iteratedFDeriv_slowDilation]
  have gg : g=fun z : X => (d:ℝ)^k • F (x+z) := rfl
  rw [gg,iteratedFDeriv_const_smul_apply' (sG.contDiffAt.of_le (by simp)),
    iteratedFDeriv_comp_add_left,smul_smul,norm_smul,Real.norm_eq_abs,abs_mul,abs_pow,abs_pow,abs_neg,
    abs_of_pos d.property,← pow_add]
  simp only [neg_smul,sub_eq_add_neg,F]

/-- A finite physical sum may carry signed real center coefficients and
arbitrary original Banach-valued fields. The true derivatives are taken
with the sites fixed as in the reference-side estimates. -/
theorem finite_physical_site_jet {«ι» : Type*} (S : Finset «ι») (A : «ι» → ℝ) (g : «ι» → X → B)
    (v : ℝ) (hv : 0≤v) (x : X) (k : ℕ) (reg : ∀ i∈S,ContDiffAt ℝ k (g i) x)
    (C : «ι» → ℝ) (paid : ∀ i∈S,v^k*‖iteratedFDeriv ℝ k (g i) x‖≤C i) :
    v^k*‖iteratedFDeriv ℝ k (fun q => ∑ i ∈ S,A i • g i q) x‖≤∑ i ∈ S,|A i| * C i := by
  rw [iteratedFDeriv_fun_sum_apply (fun i hi => (reg i hi).const_smul _)]
  calc
    _ ≤ v^k*∑ i ∈ S,‖iteratedFDeriv ℝ k (fun y => A i • g i y) x‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le ..) (pow_nonneg hv _)
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      rw [iteratedFDeriv_const_smul_apply' (reg i hi),norm_smul,Real.norm_eq_abs,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (paid i hi) (abs_nonneg _)

/-- A linear physical packet carries one square root of its spatial mass
and angular weight. Its diagonal Gram tensor carries the square. -/
def physicalPacketRoot (n : ℕ) (r d intensity weight : ℝ) : ℝ :=
  Real.sqrt ((r/d)^n*weight)*Real.sqrt intensity

theorem physicalPacketRoot_sq (n : ℕ) (r d : Pos) {t «ω» : ℝ} (ht : 0≤t) (hω : 0≤«ω») :
    (physicalPacketRoot n r d t «ω»)^2=((r:ℝ)/(d:ℝ))^n*«ω»*t := by
  rw [physicalPacketRoot,mul_pow,Real.sq_sqrt (mul_nonneg (pow_nonneg (div_nonneg r.property.le d.property.le) _) hω),
    Real.sq_sqrt ht]

theorem physicalPacketRoot_grid (n : ℕ) (d : Pos) {h : ℝ} (hh : 0<h) (δ t «ω» : ℝ) :
    physicalPacketRoot n ((d:ℝ)*h^δ) d t «ω»=h^((n:ℝ)*δ/2)*Real.sqrt «ω»*Real.sqrt t := by
  have land : ((d:ℝ)*h^δ)/(d:ℝ)=h^δ := by field_simp [d.property.ne']
  rw [physicalPacketRoot,land,← Real.rpow_mul_natCast hh.le, mul_comm δ (n:ℝ),
    Real.sqrt_mul (Real.rpow_nonneg hh.le _),Real.sqrt_eq_rpow (h^((n:ℝ)*δ)),
    ← Real.rpow_mul hh.le,show (n:ℝ)*δ*(1/2)=(n:ℝ)*δ/2 by ring]

/-- All original complex carriers over a fixed lattice of physical sites.
The compact-material price is independent of the site count, spacings,
cutoff values and observation. No derivative of an interpolated material
field is needed in this finite sum. -/
theorem exists_sampled_primaryCarrier_moments {P : Type*} [TopologicalSpace P] (K : Set P) (hk : IsCompact K)
    (H : P → Matrix (Fin n) (Fin n) ℂ) (ξ : P → StrongDual ℝ X)
    (sH : ∀ i j,ContinuousOn (fun p => H p i j) K) (sξ : ContinuousOn ξ K)
    (sym : ∀ p∈K,(H p).transpose=H p)
    (positive : ∀ p∈K,(CriticalEmbedding.NewBatch06.phaseImaginaryWeight (H p)).PosDef) (J : ℕ) :
    ∃ c > (0:ℝ),∃ M > (0:ℝ),∀ (W : Set X) (compact : IsCompact W) (r : Pos),
      let sites := physicalLatticeSites W compact r
      ∀ (label : Ix → P),(∀ i∈sites,label i∈K) → ∀ (χ : X → ℝ) (t : X → ℝ≥0) («ω» : Ix → ℝ≥0) (v d : Pos),
      (d:ℝ)≤1 → (v:ℝ)≤(d:ℝ)^2 → ∀ x,∀ k≤J,
      (v:ℝ)^k*‖iteratedFDeriv ℝ k (fun y => ∑ i ∈ sites,
        let z := physicalLatticeSite (r:ℝ) i
        (χ z*physicalPacketRoot n r d (t z) («ω» i)) • primaryCarrier (H (label i)) (ξ (label i)) z d y) x‖≤
        ∑ i ∈ sites,let z := physicalLatticeSite (r:ℝ) i
          |χ z*physicalPacketRoot n r d (t z) («ω» i)| * (M*Real.exp (-c*‖siteOffset d x z‖^2)) := by
  obtain ⟨c,hc,M,hM,paid⟩ := exists_compact_primaryCarrier_moments K hk H ξ sH sξ sym positive J 0
  refine ⟨c,hc,M,hM,?_⟩
  intro W compact r sites label hit χ t «ω» v d small native x k hk'
  let z := fun i : Ix => physicalLatticeSite (r:ℝ) i
  refine finite_physical_site_jet (B:=ℂ) sites
    (fun i => χ (z i)*physicalPacketRoot n r d (t (z i)) («ω» i))
    (fun i => primaryCarrier (H (label i)) (ξ (label i)) (z i) d)
    (v:ℝ) v.property.le x k
    (fun i _ => (primaryCarrier_smooth (H (label i)) (ξ (label i)) (z i) d).contDiffAt.of_le (by simp))
    (fun i => M*Real.exp (-c*‖siteOffset d x (z i)‖^2)) ?_
  intro i hi
  have bound := paid (label i) (hit i hi) (z i) x d v d.property small v.property native k hk'
  simp only [pow_zero,one_mul] at bound
  exact bound


variable {κ ν : Type*} [Fintype κ] [Fintype ν]
local notation "Col" => ν → MvPolynomial (Fin n) ℂ
local notation "Mat" => X → Matrix κ ν ℂ
set_option maxHeartbeats 1200000

/-- One selected source wave evaluated at the original physical site
and the original physical observer. Both powers of the radial width
in the stress operator remain in observedStress. -/
def physicalSiteStress (m : ℝ) (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ X) (z : X)
    (d w : ℝ) (car conn : Mat) (dir : Fin n → Mat) (vs : List Col) (a : κ) (x : X) : ℂ :=
  primaryCarrier H ξ z d x*((w:ℂ)*waveValue (d:ℂ)
    (fun f => observedStress m d H z (primaryNormalized m z d x) car conn dir f a) vs)

/-- The price of this wave derives from its original matrix Taylor
remainders and the true Gaussian carrier. The signed center multiplier
is charged when the physical sum is formed. -/
def siteStressCost (S J : ℕ) (m : ℝ) (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ X)
    (z x : X) (v d b w cref C₀ F : ℝ) (columns : ℕ) : ℝ :=
  let B := primaryNormalized m z d x
  let l := (Real.sqrt (2*m))⁻¹
  let U := C₀*(max 1 |l|)^J*(observerGrowth m J B)^(S+1)
  let «D» := ((n:ℝ)+2)*((columns:ℝ)*((2:ℝ)^J*U*F))
  let M := (max 1 (Real.sqrt (2*m)))^J*((w*(d/b)^S)*(d*(S+1)*«D»))
  let R := carrierJetRadius (carrierLinearIncrement H ξ z d v x) (carrierQuadraticIncrement H d v)
  (2:ℝ)^J*(cref*R^J*Real.exp (-primaryDamping H (siteOffset d x z)))*M

/-- Sum the actual modulated transport stresses on the selected physical
lattice. Each site supplies its own original three matrix fields, finite
coefficient cancellation and ray bounds. Its center cutoff and counting
weight remain visible on the resulting sum. -/
theorem exists_finite_site_stress_price (J : ℕ) :
    ∃ C > (0:ℝ),∀ (W : Set (E n)) (compact : IsCompact W) (r : Pos),
    let sites := physicalLatticeSites W compact r
    let z := fun i : Fin n → ℤ => physicalLatticeSite (r:ℝ) i
    ∀ (S : ℕ) (m : ℝ),0<m → ∀ (H : Ix → Matrix (Fin n) (Fin n) ℂ) (ξ : Ix → StrongDual ℝ (E n)),
    (∀ i∈sites,(H i).transpose=H i) →
    ∀ (v d b : Pos) (w : {t : ℝ // 0≤t}),(d:ℝ)≤b → (v:ℝ)≤d →
    ∀ (O : Set X),IsOpen O → ∀ (car conn : Ix → Mat) (dir : Ix → Fin n → Mat),
    (∀ i∈sites,∀ a j,ContDiffOn ℝ ∞ (fun y => car i y a j) O) →
    (∀ i∈sites,∀ a j,ContDiffOn ℝ ∞ (fun y => conn i y a j) O) →
    (∀ i∈sites,∀ l a j,ContDiffOn ℝ ∞ (fun y => dir i l y a j) O) →
    ∀ (χ : X → ℝ) (t : X → ℝ≥0) («ω» : Ix → ℝ≥0) (C₀ F : Ix → ℝ),(∀ i∈sites,0≤C₀ i) → (∀ i∈sites,0≤F i) →
    ∀ (vs : Ix → List Col),(∀ i∈sites,(vs i).length=S+1) →
    (∀ i∈sites,CoefficientsVanish (stressOperators m (H i) (z i) (car i) (conn i) (dir i)) (vs i)) →
    ∀ x : X,let B₀ := fun i => primaryNormalized m (z i) d x
    let l := (Real.sqrt (2*m))⁻¹
    (∀ i∈sites,∀ t∈Icc (0:ℝ) 1,z i+(t*(d:ℝ)*l) • B₀ i∈O) →
    (∀ i∈sites,∀ q≤S,SegmentRawRows m (fun y => Complex.I • car i y) (z i) (B₀ i) d b J (q+1) q (C₀ i)) →
    (∀ i∈sites,∀ q≤S,∀ t,SegmentRawRows m (dir i t) (z i) (B₀ i) d b J q q (C₀ i)) →
    (∀ i∈sites,∀ q≤S,SegmentRawRows m (conn i) (z i) (B₀ i) d b J (q-1) (max 1 q) (C₀ i)) →
    (∀ i∈sites,∀ p∈normalizeHistory ((b:ℝ):ℂ) (vs i),∀ j,
      SpatialObserverJet J (B₀ i) (fun y => MvPolynomial.eval (fun a => (y a:ℂ)) (p j)) (F i) ∧
      ∀ t,SpatialObserverJet J (B₀ i)
        (fun y => MvPolynomial.eval (fun a => (y a:ℂ)) (envelopeRow m (H i) t (p j))) (F i)) →
    ∀ a k,k≤J → (v:ℝ)^k*‖iteratedFDeriv ℝ k (fun y =>
      ∑ i ∈ sites,(χ (z i)*physicalPacketRoot n r d (t (z i)) («ω» i)) •
        physicalSiteStress m (H i) (ξ i) (z i) d w (car i) (conn i) (dir i) (vs i) a y) x‖≤
      ∑ i ∈ sites,|χ (z i)*physicalPacketRoot n r d (t (z i)) («ω» i)| * 
        siteStressCost S J m (H i) (ξ i) (z i) x v d b w C (C₀ i) (F i) (Fintype.card ν) := by
  obtain ⟨C,hC,all⟩ := exists_modulated_stress_native_price (κ:=κ) (ν:=ν) n J
  refine ⟨C,hC,?_⟩
  intro W compact r sites z S m hm H ξ sym v d b w small vn O op car conn dir sc sg sd χ t «ω» C₀ F hC₀ hF vs len cancel
    x B₀ l track pcar pdir pconn amps a k hk
  refine finite_physical_site_jet (B:=ℂ) sites
    (fun i => χ (z i)*physicalPacketRoot n r d (t (z i)) («ω» i))
    (fun i => physicalSiteStress m (H i) (ξ i) (z i) d w (car i) (conn i) (dir i) (vs i) a)
    (v:ℝ) v.property.le x k ?_
    (fun i => siteStressCost S J m (H i) (ξ i) (z i) x v d b w C (C₀ i) (F i) (Fintype.card ν)) ?_
  · intro i hi
    have hx := track i hi 1 (by simp)
    rw [one_mul] at hx
    change primaryObserver m (z i) d (primaryNormalized m (z i) d x)∈O at hx
    rw [primaryObserver_normalized m (z i) d hm d.property] at hx
    have s₁ := observedStress_wave_smoothOn m (H i) (z i) d w hm d.property O (car i) (conn i) (dir i)
      (sc i hi) (sg i hi) (sd i hi) (vs i) a
    exact (((primaryCarrier_smooth (H i) (ξ i) (z i) d).contDiffOn.mul s₁).contDiffAt (op.mem_nhds hx)).of_le (by simp)
  · intro i hi
    exact all S m (H i) (ξ i) (z i) x v d b w hm (sym i hi) small vn O op
      (car i) (conn i) (dir i) (sc i hi) (sg i hi) (sd i hi) (C₀ i) (F i) (hC₀ i hi) (hF i hi)
      (vs i) (len i hi) (cancel i hi) (track i hi) (pcar i hi) (pdir i hi) (pconn i hi) (amps i hi) a k hk

end PhysicalFields
end CriticalEmbedding.Endpoint
end
