import CriticalEmbedding.Coefficients.LocalRelativeHomology

/-!
# The transverse normal map induces an isomorphism on local relative groups

Clamping the norm at a positive radius gives a retraction to a closed
normal disk. Its extension through the origin is continuous, since the
denominator is bounded below by the radius. The homotopy on nonzero
vectors has positive radial factor at every scale. It identifies the
relative homology map of the linear normal map with an isomorphism for
all degrees and coefficients; linearization then gives the same result
for the original nonlinear chart map.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.LocalRelativeHomology

open CategoryTheory CategoryTheory.Limits AlgebraicTopology NormalDisk Set Function
open scoped Classical Topology

universe w v u

variable {E F G : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def clampScale (r : ℝ) (v : E) : ℝ := r/max r ‖v‖

theorem clampScale_pos {r : ℝ} (hr : 0<r) (v : E) : 0<clampScale r v :=
  div_pos hr (lt_of_lt_of_le hr (le_max_left _ _))

theorem clampScale_continuous {r : ℝ} (hr : 0<r) : Continuous (clampScale (E := E) r) :=
  continuous_const.div (continuous_const.max continuous_norm)
    (fun _ => (lt_of_lt_of_le hr (le_max_left _ _)).ne')

def clamp (r : ℝ) (v : E) : E := clampScale r v • v

theorem clamp_continuous {r : ℝ} (hr : 0<r) : Continuous (clamp (E := E) r) :=
  (clampScale_continuous hr).smul continuous_id

theorem clamp_disk {r : ℝ} (hr : 0<r) (v : E) : clamp r v∈Metric.closedBall (0:E) r := by
  have denom := lt_of_lt_of_le hr (le_max_left r ‖v‖)
  rw [Metric.mem_closedBall,dist_zero_right,clamp,norm_smul,Real.norm_eq_abs,abs_of_pos (clampScale_pos hr v)]
  dsimp [clampScale]
  calc
    r/max r ‖v‖*‖v‖ ≤ r/max r ‖v‖*max r ‖v‖ :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg hr.le denom.le)
    _ = r := div_mul_cancel₀ _ denom.ne'

theorem clamp_fixes {r : ℝ} (hr : 0<r) (v : Disk E r) : clamp r (v:E)=(v:E) := by
  rw [clamp,clampScale,max_eq_left (norm_disk v),div_self hr.ne',one_smul]

theorem clamp_ne_zero {r : ℝ} (hr : 0<r) {v : E} (nz : v≠0) : clamp r v≠0 :=
  smul_ne_zero (clampScale_pos hr v).ne' nz

def diskInclusion (E : Type w) [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ) :
    diskPair E r ⟶ normalPair E :=
  linearMapOfDisk r (ContinuousLinearEquiv.refl ℝ E)

def diskRetraction (E : Type w) [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ) (hr : 0<r) :
    normalPair E ⟶ diskPair E r := by
  let a : C(E,Disk E r) := ⟨fun v => ⟨clamp r v,clamp_disk hr v⟩,(clamp_continuous hr).subtype_mk _⟩
  let b : C(Deleted E,Punctured E r) := ⟨fun v => ⟨a v.val,clamp_ne_zero hr v.property⟩,
    (a.continuous.comp continuous_subtype_val).subtype_mk _⟩
  exact TopPair.ofHom (TopCat.ofHom a) (TopCat.ofHom b) rfl

theorem disk_roundtrip (r : ℝ) (hr : 0<r) :
    diskInclusion E r ≫ diskRetraction E r hr=𝟙 (diskPair E r) := by
  apply MorphismProperty.Arrow.Hom.ext
  · apply TopCat.ext
    intro v
    exact Subtype.ext (Subtype.ext (clamp_fixes hr v.val))
  · apply TopCat.ext
    intro v
    exact Subtype.ext (clamp_fixes hr v)

def clampHomotopy (r : ℝ) (t : unitInterval) (v : E) : E :=
  ((1-(t:ℝ))*clampScale r v+(t:ℝ)) • v

theorem clampHomotopy_continuous (r : ℝ) (hr : 0<r) :
    Continuous (fun p : unitInterval × E => clampHomotopy r p.1 p.2) := by
  have ht : Continuous (fun p : unitInterval × E => (p.1:ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have scale : Continuous (fun p : unitInterval × E => clampScale r p.2) :=
    (clampScale_continuous (E := E) hr).comp continuous_snd
  exact (((continuous_const.sub ht).mul scale).add ht).smul continuous_snd

theorem clampHomotopy_nonzero {r : ℝ} (hr : 0<r) (t : unitInterval) {v : E} (nz : v≠0) :
    clampHomotopy r t v≠0 := by
  apply smul_ne_zero _ nz
  have hc := clampScale_pos hr v
  by_cases ht : (t:ℝ)=0
  · simpa [ht] using hc.ne'
  · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) hc.le)
      (lt_of_le_of_ne t.property.1 (Ne.symm ht))).ne'

@[simp] theorem clampHomotopy_zero (r : ℝ) (v : E) : clampHomotopy r 0 v=clamp r v := by
  simp [clampHomotopy,clamp]
@[simp] theorem clampHomotopy_one (r : ℝ) (v : E) : clampHomotopy r 1 v=v := by
  simp [clampHomotopy]

theorem clampHomotopy_fixes_disk (r : ℝ) (hr : 0<r) (t : unitInterval) (v : Disk E r) :
    clampHomotopy r t (v:E)=(v:E) := by
  rw [clampHomotopy,clampScale,max_eq_left (norm_disk v),div_self hr.ne',mul_one,sub_add_cancel,one_smul]

private def ambientClamp (r : ℝ) (hr : 0<r) : C(E,E) :=
  ⟨clamp (E := E) r,clamp_continuous (E := E) hr⟩

private def deletedClamp (r : ℝ) (hr : 0<r) : C(Deleted E,Deleted E) :=
  ⟨fun x => ⟨clamp (E := E) r x.val,clamp_ne_zero (E := E) hr x.property⟩,
    ((clamp_continuous (E := E) hr).comp continuous_subtype_val).subtype_mk _⟩

private def ambientClampH (r : ℝ) (hr : 0<r) : (ambientClamp (E := E) r hr).Homotopy (ContinuousMap.id E) where
  toFun p := clampHomotopy (E := E) r p.1 p.2
  continuous_toFun := clampHomotopy_continuous (E := E) r hr
  map_zero_left := clampHomotopy_zero (E := E) r
  map_one_left := clampHomotopy_one (E := E) r

private def deletedClampH (r : ℝ) (hr : 0<r) : (deletedClamp (E := E) r hr).Homotopy (ContinuousMap.id (Deleted E)) where
  toFun p := ⟨clampHomotopy (E := E) r p.1 p.2.val,clampHomotopy_nonzero (E := E) hr p.1 p.2.property⟩
  continuous_toFun := ((clampHomotopy_continuous (E := E) r hr).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  map_zero_left v := Subtype.ext (clampHomotopy_zero (E := E) r v.val)
  map_one_left v := Subtype.ext (clampHomotopy_one (E := E) r v.val)

/-- The restriction to the original disk stays fixed throughout the
homotopy as the larger space retracts to that disk. -/
def normal_roundtrip (r : ℝ) (hr : 0<r) :
    TopPair.Homotopy (diskRetraction E r hr ≫ diskInclusion E r) (𝟙 (normalPair E)) where
  fst := ambientClampH (E := E) r hr
  snd := deletedClampH (E := E) r hr
  w := by apply TopCat.ext; intro p; rfl

/-- The map of full normal pairs induced by a linear isomorphism. -/
def normalLinear (A : E ≃L[ℝ] F) : normalPair E ⟶ normalPair F :=
  TopPair.ofHom (TopCat.ofHom ⟨A,A.continuous⟩)
    (TopCat.ofHom ⟨fun v : Deleted E => ⟨A v.val,fun h => v.property (A.injective (h.trans (map_zero A).symm))⟩,
      (A.continuous.comp continuous_subtype_val).subtype_mk _⟩) rfl

theorem normalLinear_comp (A : E ≃L[ℝ] F) (B : F ≃L[ℝ] G) :
    normalLinear A ≫ normalLinear B=normalLinear (A.trans B) := by
  apply MorphismProperty.Arrow.Hom.ext <;> rfl

def normalLinearIso (A : E ≃L[ℝ] F) : normalPair E ≅ normalPair F where
  hom := normalLinear A
  inv := normalLinear A.symm
  hom_inv_id := by
    apply MorphismProperty.Arrow.Hom.ext
    · exact TopCat.ext (fun v => Subtype.ext (A.symm_apply_apply v.val))
    · exact TopCat.ext A.symm_apply_apply
  inv_hom_id := by
    apply MorphismProperty.Arrow.Hom.ext
    · exact TopCat.ext (fun v => Subtype.ext (A.apply_symm_apply v.val))
    · exact TopCat.ext A.apply_symm_apply

theorem disk_linear_factor (r : ℝ) (A : E ≃L[ℝ] F) :
    linearMapOfDisk r A=diskInclusion E r ≫ normalLinear A := by
  apply MorphismProperty.Arrow.Hom.ext <;> rfl

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]

/-- Absolute vanishing for the ambient normal space permits the
genuine pair homotopy to be evaluated on every relative group. -/
theorem normal_homotopy_eq {X : TopPair.{w}} {f g : X ⟶ normalPair F}
    (H : TopPair.Homotopy f g) (R : C) (n : ℕ) :
    (relative R n).map f=(relative R n).map g := by
  cases n with
  | zero => exact eq_zero_degree_of_ambient_homotopy f g R H.fst
  | succ k => exact eq_of_subspace_homotopy f g R k H.snd (isZero_vector_homology F R k)

def diskInclusionIso (E : Type w) [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ) (hr : 0<r)
    (R : C) (n : ℕ) : (relative R n).obj (diskPair E r) ≅ (relative R n).obj (normalPair E) where
  hom := (relative R n).map (diskInclusion E r)
  inv := (relative R n).map (diskRetraction E r hr)
  hom_inv_id := by rw [← (relative R n).map_comp,disk_roundtrip,(relative R n).map_id]
  inv_hom_id := by rw [← (relative R n).map_comp,normal_homotopy_eq (normal_roundtrip r hr) R n,(relative R n).map_id]

/-- In all degrees this is the homomorphism of relative singular
homology induced by the actual derivative, including its sign. -/
def linearDiskIso (r : ℝ) (hr : 0<r) (A : E ≃L[ℝ] F) (R : C) (n : ℕ) :
    (relative R n).obj (diskPair E r) ≅ (relative R n).obj (normalPair F) :=
  diskInclusionIso E r hr R n ≪≫ (relative R n).mapIso (normalLinearIso A)

theorem linearDiskIso_hom (r : ℝ) (hr : 0<r) (A : E ≃L[ℝ] F) (R : C) (n : ℕ) :
    (linearDiskIso r hr A R n).hom=(relative R n).map (linearMapOfDisk r A) := by
  rw [disk_linear_factor,Functor.map_comp]
  rfl

/-- The nonlinear transverse map is invertible on actual local
relative singular groups; the inverse is induced by the radial
clamping map after applying the inverse of the derivative. -/
theorem nonlinear_relative_isIso (r : ℝ) (hr : 0<r) (f : E → F) (A : E ≃L[ℝ] F)
    (zero : f 0=0) (deriv : HasFDerivAt f A.toContinuousLinearMap 0)
    (cont : ContinuousOn f (Metric.closedBall 0 r))
    (bound : ∀ v∈Metric.closedBall (0:E) r, ‖f v-A v‖≤(inverseMargin A/2)*‖v‖)
    (R : C) (n : ℕ) :
    IsIso ((relative R n).map (nonlinearMapOfDisk r f A cont bound)) := by
  rw [← linearized_relative_map r hr f A zero deriv cont bound R n,← linearDiskIso_hom r hr]
  infer_instance

/-- After shrinking once, the same conclusion holds for the given
chart at every degree, without choosing an orientation or lower bound. -/
theorem transverse_isIso (f : E → F) (A : E ≃L[ℝ] F) (U : Set E)
    (openU : IsOpen U) (inU : 0∈U) (smooth : ContinuousOn f U)
    (zero : f 0=0) (deriv : HasFDerivAt f A.toContinuousLinearMap 0) :
    ∃ r : ℝ, ∃ hr : 0<r, ∃ sub : Metric.closedBall 0 r⊆U,
      ∃ bound : ∀ v∈Metric.closedBall (0:E) r, ‖f v-A v‖≤(inverseMargin A/2)*‖v‖,
      ∀ (R : C) (n : ℕ),
        IsIso ((relative R n).map (nonlinearMapOfDisk r f A (smooth.mono sub) bound)) := by
  obtain ⟨r,hr,sub,bound⟩ := exists_normal_radius f A U openU inU zero deriv
  exact ⟨r,hr,sub,bound,nonlinear_relative_isIso r hr f A zero deriv (smooth.mono sub) bound⟩

#print axioms normal_roundtrip
#print axioms linearDiskIso_hom
#print axioms nonlinear_relative_isIso
#print axioms transverse_isIso

end CriticalEmbedding.Coefficients.LocalRelativeHomology
