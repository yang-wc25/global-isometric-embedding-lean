import CriticalEmbedding.Coefficients.IncidenceOrientationSystem
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The punctured normal disk and linearization of a transverse slice

Normal disks are taken in the actual quotient norm. The punctured closed
disk deformation retracts to its sphere. Near a zero with invertible normal
derivative the rescaling t⁻¹ f(t v) extends continuously to t = 0, where
it is the actual derivative. A uniform inverse norm estimate keeps every
nonzero vector off the zero section throughout the homotopy.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.NormalDisk

open Set Function Filter Metric
open scoped Classical Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev Disk (E : Type*) [NormedAddCommGroup E] (r : ℝ) := Metric.closedBall (0:E) r
abbrev Boundary (E : Type*) [NormedAddCommGroup E] (r : ℝ) := Metric.sphere (0:E) r
abbrev Punctured (E : Type*) [NormedAddCommGroup E] (r : ℝ) := {x : Disk E r // (x:E)≠0}
abbrev Deleted (F : Type*) [Zero F] := {y : F // y≠0}

theorem norm_disk {r : ℝ} (x : Disk E r) : ‖(x:E)‖≤r :=
  by simpa only [Metric.mem_closedBall,dist_zero_right] using x.property

theorem norm_boundary {r : ℝ} (x : Boundary E r) : ‖(x:E)‖=r :=
  by simpa only [Metric.mem_sphere,dist_zero_right] using x.property

private def boundaryPoint (r : ℝ) (hr : 0 < r) (x : Boundary E r) : Punctured E r := by
  refine ⟨⟨x.val,Metric.sphere_subset_closedBall x.property⟩,?_⟩
  change x.val ≠ 0
  intro hx
  have h := norm_boundary x
  rw [hx,norm_zero] at h
  exact hr.ne' h.symm

def includeBoundary (r : ℝ) (hr : 0 < r) : C(Boundary E r,Punctured E r) :=
  ⟨boundaryPoint r hr,by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val⟩

/-- Projection to the boundary with the original radius. -/
def radialProject (r : ℝ) (hr : 0<r) : C(Punctured E r,Boundary E r) where
  toFun x := ⟨(r/‖(x.val:E)‖) • (x.val:E),by
    have nz : 0<‖(x.val:E)‖ := norm_pos_iff.mpr x.property
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hr nz),div_mul_cancel₀ _ nz.ne']⟩
  continuous_toFun := by
    let v : Punctured E r → E := fun x => x.val.val
    have hv : Continuous v := continuous_subtype_val.comp continuous_subtype_val
    exact ((continuous_const.div hv.norm (fun x => norm_ne_zero_iff.mpr x.property)).smul hv).subtype_mk _

def radialFactor {r : ℝ} (t : unitInterval) (x : Punctured E r) : ℝ :=
  (1-(t:ℝ))+(t:ℝ)*(r/‖(x.val:E)‖)

theorem radialFactor_ge_one {r : ℝ} (t : unitInterval) (x : Punctured E r) :
    1≤radialFactor t x := by
  have pos := norm_pos_iff.mpr x.property
  have h : 1≤r/‖(x.val:E)‖ := (le_div_iff₀ pos).mpr (by simpa using norm_disk x.val)
  have ht := mul_le_mul_of_nonneg_left h t.property.1
  dsimp [radialFactor]
  linarith

theorem radial_norm {r : ℝ} (t : unitInterval) (x : Punctured E r) :
    ‖radialFactor t x • (x.val:E)‖=(1-(t:ℝ))*‖(x.val:E)‖+(t:ℝ)*r := by
  have pos := norm_pos_iff.mpr x.property
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ((by norm_num : (0:ℝ)≤1).trans (radialFactor_ge_one t x))]
  dsimp [radialFactor]
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ pos.ne']

def radialHomotopy (r : ℝ) (t : unitInterval) (x : Punctured E r) : Punctured E r := by
  refine ⟨⟨radialFactor t x • (x.val:E),?_⟩,?_⟩
  · rw [Metric.mem_closedBall,dist_zero_right,radial_norm]
    have h := mul_le_mul_of_nonneg_left (norm_disk x.val) (sub_nonneg.mpr t.property.2)
    linarith
  · exact smul_ne_zero (lt_of_lt_of_le zero_lt_one (radialFactor_ge_one t x)).ne' x.property

theorem radialHomotopy_continuous (r : ℝ) :
    Continuous (fun p : unitInterval × Punctured E r => radialHomotopy r p.1 p.2) := by
  let v : unitInterval × Punctured E r → E := fun p => p.2.val.val
  have hv : Continuous v := continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
  have ht : Continuous (fun p : unitInterval × Punctured E r => (p.1:ℝ)) := continuous_subtype_val.comp continuous_fst
  exact ((((continuous_const.sub ht).add (ht.mul (continuous_const.div hv.norm (fun p =>
    norm_ne_zero_iff.mpr p.2.property)))).smul hv).subtype_mk _).subtype_mk _

theorem radialHomotopy_zero (r : ℝ) (x : Punctured E r) : radialHomotopy r 0 x=x := by
  apply Subtype.ext
  apply Subtype.ext
  change radialFactor 0 x • (x.val:E)=(x.val:E)
  simp [radialFactor]

theorem radialHomotopy_one (r : ℝ) (hr : 0<r) (x : Punctured E r) :
    radialHomotopy r 1 x=includeBoundary r hr (radialProject r hr x) := by
  apply Subtype.ext
  apply Subtype.ext
  change radialFactor 1 x • (x.val:E)=(r/‖(x.val:E)‖) • (x.val:E)
  simp [radialFactor]

theorem radial_fixes_boundary (r : ℝ) (hr : 0<r) (t : unitInterval) (x : Boundary E r) :
    radialHomotopy r t (includeBoundary r hr x)=includeBoundary r hr x := by
  apply Subtype.ext
  apply Subtype.ext
  change ((1-(t:ℝ))+(t:ℝ)*(r/‖(x:E)‖)) • (x:E)=(x:E)
  rw [norm_boundary,div_self hr.ne',mul_one,sub_add_cancel,one_smul]

/-- Inclusion of the boundary is an actual homotopy equivalence. The
puncture is respected even for a negative orientation of disk coordinates. -/
def boundaryInclusion (r : ℝ) (hr : 0<r) :
    ContinuousMap.HomotopyEquiv (Boundary E r) (Punctured E r) where
  toFun := includeBoundary r hr
  invFun := radialProject r hr
  left_inv := by
    have h : (radialProject r hr).comp (includeBoundary (E := E) r hr)=.id _ := by
      apply ContinuousMap.ext
      intro x
      apply Subtype.ext
      change (r/‖(x:E)‖) • (x:E)=(x:E)
      rw [norm_boundary,div_self hr.ne',one_smul]
    rw [h]
  right_inv := by
    apply Nonempty.intro
    apply ContinuousMap.Homotopy.symm
    exact {
      toFun := fun p => radialHomotopy r p.1 p.2
      continuous_toFun := radialHomotopy_continuous r
      map_zero_left := radialHomotopy_zero r
      map_one_left := radialHomotopy_one r hr }

variable (f : E → F) (A : E ≃L[ℝ] F)

/-- Rescale in the normal direction on both sides of the chart map. -/
def rescale (t : ℝ) (v : E) : F := if t=0 then A v else t⁻¹ • f (t • v)

@[simp] theorem rescale_zero (v : E) : rescale f A 0 v=A v := by simp [rescale]
@[simp] theorem rescale_one (v : E) : rescale f A 1 v=f v := by simp [rescale]

def inverseMargin : ℝ := (‖A.symm.toContinuousLinearMap‖+1)⁻¹

theorem inverseMargin_pos : 0 < inverseMargin A := by
  unfold inverseMargin
  positivity

theorem derivative_lower (v : E) : inverseMargin A*‖v‖≤‖A v‖ := by
  let N := ‖A.symm.toContinuousLinearMap‖
  have h : ‖v‖≤N*‖A v‖ := by
    simpa only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] using
      A.symm.toContinuousLinearMap.le_opNorm (A v)
  have h' : ‖v‖≤(N+1)*‖A v‖ := by nlinarith [norm_nonneg (A v)]
  change (N+1)⁻¹*‖v‖≤‖A v‖
  rw [← div_eq_inv_mul]
  exact (div_le_iff₀ (by dsimp [N]; positivity)).mpr (by simpa only [mul_comm] using h')

theorem remainder_small (zero : f 0=0) (deriv : HasFDerivAt f A.toContinuousLinearMap 0)
    (η : ℝ) (hη : 0<η) :
    ∀ᶠ v in 𝓝 (0:E), ‖f v-A v‖≤η*‖v‖ := by
  simpa only [zero,sub_zero,ContinuousLinearEquiv.coe_coe] using deriv.isLittleO.bound hη

theorem rescale_error (t : ℝ) (v : E) (η : ℝ) (hη : 0≤η)
    (small : ‖f (t • v)-A (t • v)‖≤η*‖t • v‖) :
    ‖rescale f A t v-A v‖≤η*‖v‖ := by
  by_cases h : t=0
  · subst t
    rw [rescale_zero,sub_self,norm_zero]
    exact mul_nonneg hη (norm_nonneg _)
  have ht : |t|≠0 := abs_ne_zero.mpr h
  have eq : rescale f A t v-A v=t⁻¹ • (f (t • v)-A (t • v)) := by
    rw [rescale,if_neg h,smul_sub,map_smul,smul_smul,inv_mul_cancel₀ h,one_smul]
  rw [eq,norm_smul,Real.norm_eq_abs,abs_inv]
  rw [norm_smul,Real.norm_eq_abs] at small
  calc
    _ ≤ |t|⁻¹ * (η * (|t| * ‖v‖)) := mul_le_mul_of_nonneg_left small (inv_nonneg.mpr (abs_nonneg _))
    _ = _ := by field_simp [ht] <;> ring

/-- Choose one normal radius for both the coordinate chart domain and
the uniform derivative estimate on the entire closed disk. -/
theorem exists_normal_radius (U : Set E) (openU : IsOpen U) (inU : 0∈U)
    (zero : f 0=0) (deriv : HasFDerivAt f A.toContinuousLinearMap 0) :
    ∃ r : ℝ,0<r ∧ Metric.closedBall (0:E) r⊆U ∧
      ∀ v∈Metric.closedBall (0:E) r, ‖f v-A v‖≤(inverseMargin A/2)*‖v‖ := by
  have η : 0 < inverseMargin A/2 := half_pos (inverseMargin_pos A)
  have both : ∀ᶠ v in 𝓝 (0:E),v∈U ∧ ‖f v-A v‖≤(inverseMargin A/2)*‖v‖ :=
    Filter.Eventually.and (openU.mem_nhds inU) (remainder_small f A zero deriv _ η)
  obtain ⟨a,ha,h⟩ := Metric.mem_nhds_iff.mp both
  refine ⟨a/2,half_pos ha,?_,?_⟩
  · intro v hv
    exact (h (show v∈Metric.ball (0:E) a from lt_of_le_of_lt hv (half_lt_self ha))).1
  · intro v hv
    exact (h (show v∈Metric.ball (0:E) a from lt_of_le_of_lt hv (half_lt_self ha))).2

theorem scaled_mem_disk {r : ℝ} (t : unitInterval) (x : Disk E r) :
    (t:ℝ) • (x:E)∈Metric.closedBall (0:E) r := by
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans (norm_disk x)

/-- A nonzero input stays off the zero section at all intermediate
scales, quantitatively and with the same radius as the chart map. -/
theorem rescale_lower {r : ℝ}
    (bound : ∀ v∈Metric.closedBall (0:E) r, ‖f v-A v‖≤(inverseMargin A/2)*‖v‖)
    (t : unitInterval) (x : Disk E r) :
    (inverseMargin A/2)*‖(x:E)‖≤‖rescale f A t x‖ := by
  have err := rescale_error f A (t:ℝ) (x:E) (inverseMargin A/2)
    (half_pos (inverseMargin_pos A)).le (bound _ (scaled_mem_disk t x))
  have low := derivative_lower A (x:E)
  have tri := norm_sub_norm_le (A (x:E)) (rescale f A t x)
  rw [norm_sub_rev] at tri
  linarith

theorem rescale_nonzero {r : ℝ}
    (bound : ∀ v∈Metric.closedBall (0:E) r, ‖f v-A v‖≤(inverseMargin A/2)*‖v‖)
    (t : unitInterval) (x : Punctured E r) : rescale f A t x.val≠0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (mul_pos (half_pos (inverseMargin_pos A))
    (norm_pos_iff.mpr x.property)) (rescale_lower f A bound t x.val))

/-- Joint continuity at the collapsed scale uses the little-o estimate
uniformly in the whole closed disk. The nonzero scales use continuity
of the original function only within the coordinate neighborhood. -/
theorem rescale_continuous (r : ℝ) (hr : 0<r) (zero : f 0=0)
    (deriv : HasFDerivAt f A.toContinuousLinearMap 0) (cont : ContinuousOn f (Metric.closedBall 0 r)) :
    Continuous (fun p : unitInterval × Disk E r => rescale f A p.1 p.2) := by
  let T : unitInterval × Disk E r → ℝ := fun p => p.1.val
  let V : unitInterval × Disk E r → E := fun p => p.2.val
  have ht : Continuous T := continuous_subtype_val.comp continuous_fst
  have hv : Continuous V := continuous_subtype_val.comp continuous_snd
  have harg : Continuous (fun p => T p • V p) := ht.smul hv
  have hval : Continuous (fun p => f (T p • V p)) :=
    cont.comp_continuous harg (fun p => scaled_mem_disk p.1 p.2)
  apply continuous_iff_continuousAt.mpr
  intro p₀
  by_cases hz : T p₀=0
  · have tend : Tendsto (fun p => T p • V p) (𝓝 p₀) (𝓝 (0:E)) := by
      have h := harg.continuousAt (x := p₀)
      change Tendsto (fun p => T p • V p) (𝓝 p₀) (𝓝 (T p₀ • V p₀)) at h
      rwa [hz,zero_smul] at h
    have err : Tendsto (fun p => rescale f A (T p) (V p)-A (V p)) (𝓝 p₀) (𝓝 (0:F)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      let η := ε/(r+1)
      have denom : 0<r+1 := by linarith
      have hp : 0<η := div_pos hε denom
      have hs := tend.eventually (remainder_small f A zero deriv η hp)
      filter_upwards [hs] with p small
      rw [dist_zero_right]
      calc
        _ ≤ η*‖V p‖ := rescale_error f A (T p) (V p) η hp.le small
        _ ≤ η*r := mul_le_mul_of_nonneg_left (norm_disk p.2) hp.le
        _ < η*(r+1) := mul_lt_mul_of_pos_left (by linarith) hp
        _ = ε := div_mul_cancel₀ _ denom.ne'
    have add := err.add ((A.continuous.comp hv).continuousAt (x := p₀))
    change Tendsto (fun p => rescale f A (T p) (V p)) (𝓝 p₀) (𝓝 (rescale f A (T p₀) (V p₀)))
    simpa only [Function.comp_apply,sub_add_cancel,zero_add,hz,rescale_zero] using add
  · apply (ht.continuousAt.inv₀ hz |>.smul hval.continuousAt).congr_of_eventuallyEq
    have hne : ∀ᶠ p in 𝓝 p₀,T p≠0 := ht.continuousAt.eventually_ne hz
    filter_upwards [hne] with p hp
    exact if_neg hp

/-- Homotopy on the closed disk, from the actual derivative to the
original normal map. -/
def diskHomotopy (r : ℝ) (hr : 0<r) (zero : f 0=0)
    (deriv : HasFDerivAt f A.toContinuousLinearMap 0) (cont : ContinuousOn f (Metric.closedBall 0 r)) :
    ContinuousMap.Homotopy
      (⟨fun x : Disk E r => A (x:E),A.continuous.comp continuous_subtype_val⟩ : C(Disk E r,F))
      ⟨fun x => f (x:E),cont.domRestrict⟩ where
  toFun p := rescale f A p.1 p.2
  continuous_toFun := rescale_continuous f A r hr zero deriv cont
  map_zero_left := fun _ => rescale_zero _ _ _
  map_one_left := fun _ => rescale_one _ _ _

def puncturedLinear (r : ℝ) : C(Punctured E r,Deleted F) := by
  have nonzero (x : Punctured E r) : A (x.val:E) ≠ 0 := fun h =>
    x.property (A.injective (h.trans (map_zero A).symm))
  refine ⟨fun x => ⟨A (x.val:E),nonzero x⟩,?_⟩
  exact ((A.continuous.comp continuous_subtype_val).comp continuous_subtype_val).subtype_mk _

def puncturedOriginal (r : ℝ) (cont : ContinuousOn f (Metric.closedBall 0 r))
    (bound : ∀ v∈Metric.closedBall (0:E) r, ‖f v-A v‖≤(inverseMargin A/2)*‖v‖) :
    C(Punctured E r,Deleted F) := by
  have nonzero (x : Punctured E r) : f (x.val:E) ≠ 0 := by
    have hn := rescale_nonzero f A bound 1 x
    change rescale f A (1:ℝ) (x.val:E) ≠ 0 at hn
    rwa [rescale_one] at hn
  refine ⟨fun x => ⟨f (x.val:E),nonzero x⟩,?_⟩
  exact (cont.domRestrict.comp continuous_subtype_val).subtype_mk _

/-- The same homotopy on the deleted disk, including when the
isomorphism of normal coordinates reverses orientation. -/
def puncturedHomotopy (r : ℝ) (hr : 0<r) (zero : f 0=0)
    (deriv : HasFDerivAt f A.toContinuousLinearMap 0) (cont : ContinuousOn f (Metric.closedBall 0 r))
    (bound : ∀ v∈Metric.closedBall (0:E) r, ‖f v-A v‖≤(inverseMargin A/2)*‖v‖) :
    ContinuousMap.Homotopy (puncturedLinear A r) (puncturedOriginal f A r cont bound) where
  toFun p := ⟨rescale f A p.1 p.2.val,rescale_nonzero f A bound p.1 p.2⟩
  continuous_toFun := ((rescale_continuous f A r hr zero deriv cont).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  map_zero_left := fun x => Subtype.ext (rescale_zero f A (x.val:E))
  map_one_left := fun x => Subtype.ext (rescale_one f A (x.val:E))

/-- Both homotopies have the very same ambient value. -/
theorem pair_square (r : ℝ) (hr : 0<r) (zero : f 0=0)
    (deriv : HasFDerivAt f A.toContinuousLinearMap 0) (cont : ContinuousOn f (Metric.closedBall 0 r))
    (bound : ∀ v∈Metric.closedBall (0:E) r, ‖f v-A v‖≤(inverseMargin A/2)*‖v‖)
    (t : unitInterval) (x : Punctured E r) :
    (puncturedHomotopy f A r hr zero deriv cont bound (t,x) : F)=
      diskHomotopy f A r hr zero deriv cont (t,x.val) := rfl

section Quotient

variable {P S Z D : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [AddCommGroup Z] [Module ℝ Z] [AddCommGroup D] [Module ℝ D]

open IncidenceNormal IncidenceOrientation

private local instance normal_closed {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (K : Submodule ℝ V) : IsClosed (K : Set V) :=
  K.closed_of_finiteDimensional

private local instance normal_quotient {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (K : Submodule ℝ V) : NormedAddCommGroup (V ⧸ K) :=
  Submodule.Quotient.normedAddCommGroup K

/-- The bounded normal derivative of the transverse slice uses the two
original quotient norms and the actual quotient derivative. -/
def sliceDerivative (A : P →ₗ[ℝ] D) (B : Z →ₗ[ℝ] D) (i : S →ₗ[ℝ] P)
    (onto : Surjective A) (small : Surjective (A.comp i)) :
    (S ⧸ projectedTangent (A.comp i) B) ≃L[ℝ] (P ⧸ projectedTangent A B) :=
  (sliceEquiv A B i onto small).toContinuousLinearEquiv

@[simp] theorem sliceDerivative_mk (A : P →ₗ[ℝ] D) (B : Z →ₗ[ℝ] D) (i : S →ₗ[ℝ] P)
    (onto : Surjective A) (small : Surjective (A.comp i)) (v : S) :
    sliceDerivative A B i onto small ((projectedTangent (A.comp i) B).mkQ v)=
      (projectedTangent A B).mkQ (i v) :=
  sliceNormal_mk A B i v

/-- For the actual two incidence normals choose a disk on which the
nonlinear normal map is homotopic as a pair map to the derivative. The
inequality bounds all scales and all nonzero vectors on that disk. -/
theorem transverse_chart_disk (A : P →ₗ[ℝ] D) (B : Z →ₗ[ℝ] D) (i : S →ₗ[ℝ] P)
    (onto : Surjective A) (small : Surjective (A.comp i))
    (g : (S ⧸ projectedTangent (A.comp i) B) → (P ⧸ projectedTangent A B))
    (U : Set (S ⧸ projectedTangent (A.comp i) B)) (ho : IsOpen U) (hU : 0∈U)
    (hg : ContinuousOn g U) (zero : g 0=0)
    (deriv : HasFDerivAt g (sliceDerivative A B i onto small).toContinuousLinearMap 0) :
    let L := sliceDerivative A B i onto small
    ∃ r : ℝ,0<r ∧ Metric.closedBall 0 r⊆U ∧
      Continuous (fun p : unitInterval × Disk (S ⧸ projectedTangent (A.comp i) B) r =>
        rescale g L p.1 p.2) ∧
      ∀ t : unitInterval, ∀ x : Disk (S ⧸ projectedTangent (A.comp i) B) r,
        (inverseMargin L/2)*‖x.val‖≤‖rescale g L t x‖ := by
  intro L
  obtain ⟨r,hr,sub,bound⟩ := exists_normal_radius g L U ho hU zero deriv
  exact ⟨r,hr,sub,rescale_continuous g L r hr zero deriv (hg.mono sub),rescale_lower g L bound⟩

end Quotient

#print axioms boundaryInclusion
#print axioms rescale_continuous
#print axioms puncturedHomotopy
#print axioms pair_square
#print axioms transverse_chart_disk

end CriticalEmbedding.Coefficients.NormalDisk
