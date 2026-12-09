import CriticalEmbedding.Coefficients.NativeStableHeld
import CriticalEmbedding.Coefficients.NativeStressKernel
import CriticalEmbedding.Installation.PulseRotation
import Mathlib.Topology.UnitInterval

/-! # Removing a named line from the stable held-kernel comparison

A unit homotopy in a metric vector bundle over a compact base admits one
finite time subdivision for all material points. The successive rotations
are operators on the original fibers. Their product transports the first
unit and the whole orthogonal complement to the last one. For a split
surjection the perpendicular hyperplane of the last scalar reading is
exactly the kernel plus the remaining named values.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function InnerProductSpace
open scoped ContDiff

namespace CriticalEmbedding.Coefficients.FlagStarRows.HeldLine

open CriticalEmbedding.Installation.PulseRotation

section CompactMesh

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  {V : K → Type*} [∀ x, NormedAddCommGroup (V x)]

/-- A common positive time separation for the closed set of pairs whose
fiberwise displacement is at least one. This also covers the empty base. -/
theorem small_time_gap (u : unitInterval → (x : K) → V x)
    (hc : Continuous (fun z : (unitInterval × unitInterval) × K =>
      ‖u z.1.1 z.2-u z.1.2 z.2‖)) :
    ∃ δ : ℝ, 0<δ ∧ ∀ s t : unitInterval, |(s:ℝ)-(t:ℝ)|<δ →
      ∀ x : K, ‖u s x-u t x‖<1 := by
  let B : Set ((unitInterval × unitInterval) × K) :=
    {z | 1 ≤ ‖u z.1.1 z.2-u z.1.2 z.2‖}
  let time (z : (unitInterval × unitInterval) × K) := |(z.1.1:ℝ)-(z.1.2:ℝ)|
  have hB : IsClosed B := isClosed_le continuous_const hc
  have ht : Continuous time := by
    exact ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).sub
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).abs
  have hp : ∀ z ∈ B, 0 < time z := by
    rintro ⟨⟨s,t⟩,x⟩ h
    apply abs_pos.mpr
    intro he
    have eq : s=t := Subtype.ext (sub_eq_zero.mp he)
    change 1 ≤ ‖u s x-u t x‖ at h
    norm_num [eq] at h
  obtain ⟨δ,hδ,sep⟩ := hB.isCompact.exists_forall_le' ht.continuousOn hp
  refine ⟨δ,hδ,?_⟩
  intro s t hst x
  by_contra! h
  exact (not_le_of_gt hst) (sep ((s,t),x) h)

/-- One mesh independent of the point of the base, with its final value
attained at the same finite index on every fiber. -/
theorem compact_unit_mesh (u : unitInterval → (x : K) → V x)
    (hc : Continuous (fun z : (unitInterval × unitInterval) × K =>
      ‖u z.1.1 z.2-u z.1.2 z.2‖)) :
    ∃ (t : ℕ → unitInterval) (N : ℕ), t 0=0 ∧ t N=1 ∧ Monotone t ∧
      ∀ j x, ‖u (t j) x-u (t (j+1)) x‖<1 := by
  obtain ⟨δ,hδ,hclose⟩ := small_time_gap u hc
  let t : ℕ → unitInterval := Set.Icc.addNSMul (a := (0:ℝ)) (b := 1) zero_le_one (δ/2)
  have hh : 0<δ/2 := half_pos hδ
  have monot : Monotone t := Set.Icc.monotone_addNSMul zero_le_one hh.le
  obtain ⟨N,hN⟩ := Set.Icc.addNSMul_eq_right (a := (0:ℝ)) (b := 1) zero_le_one hh
  refine ⟨t,N,Subtype.ext (Set.Icc.addNSMul_zero zero_le_one),
    Subtype.ext (hN N le_rfl),monot,?_⟩
  intro j x
  refine hclose (t j) (t (j+1)) ?_ x
  rw [abs_sub_comm]
  exact (Set.Icc.abs_sub_addNSMul_le (a := (0:ℝ)) (b := 1) zero_le_one hh.le j
    (t := t (j+1)) ⟨monot (Nat.le_succ j),le_rfl⟩).trans_lt (half_lt_self hδ)

end CompactMesh

section Rotations

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A unit cannot be closer than one to its antipode. -/
theorem close_not_antipodal {p k : V} (hp : ‖p‖=1) (hclose : ‖p-k‖<1) : k≠-p := by
  intro eq
  rw [eq,sub_neg_eq_add,← two_smul ℝ p,norm_smul,hp,mul_one] at hclose
  norm_num at hclose

/-- The order of the factors follows increasing homotopy time. -/
def rotationChain (u : ℕ → V) : ℕ → V ≃ₗᵢ[ℝ] V
  | 0 => LinearIsometryEquiv.refl ℝ V
  | j+1 => (rotationChain u j).trans (lineRotation (u j) (u (j+1)))

/-- The operator form of the product uses the smooth formula on the
non-antipodal locus, including all directions transverse to the two-plane. -/
def chainOperator (u : ℕ → V) : ℕ → V →L[ℝ] V
  | 0 => ContinuousLinearMap.id ℝ V
  | j+1 => (rotation (u j) (u (j+1))).comp (chainOperator u j)

theorem chainOperator_isometry (u : ℕ → V) (N : ℕ) (unit : ∀ j, ‖u j‖=1)
    (close : ∀ j, ‖u j-u (j+1)‖<1) :
    chainOperator u N = (rotationChain u N).toContinuousLinearEquiv.toContinuousLinearMap := by
  induction N with
  | zero => rfl
  | succ j ih =>
    ext v
    have hd := (denominator_pos _ _ (unit j) (unit (j+1))
      (close_not_antipodal (unit j) (close j))).ne'
    change rotation (u j) (u (j+1)) (chainOperator u j v) =
      lineRotation (u j) (u (j+1)) (rotationChain u j v)
    rw [ih,rotation_eq_lineRotation _ _ (unit j) (unit (j+1)) hd] <;> rfl

theorem rotationChain_unit (u : ℕ → V) (N : ℕ) (unit : ∀ j, ‖u j‖=1)
    (close : ∀ j, ‖u j-u (j+1)‖<1) : rotationChain u N (u 0)=u N := by
  induction N with
  | zero => rfl
  | succ j ih =>
    have hd := (denominator_pos _ _ (unit j) (unit (j+1))
      (close_not_antipodal (unit j) (close j))).ne'
    change lineRotation (u j) (u (j+1)) (rotationChain u j (u 0)) = u (j+1)
    rw [ih]
    have h := rotation_sends_held _ _ (unit j) (unit (j+1)) hd
    rw [rotation_eq_lineRotation _ _ (unit j) (unit (j+1)) hd] at h
    exact h

/-- Functoriality of the orthogonal hyperplane under the same isometry. -/
theorem map_normal_hyperplane (Q : V ≃ₗᵢ[ℝ] V) {p k : V} (hp : Q p = k) :
    ((ℝ ∙ p)ᗮ).map Q.toLinearEquiv.toLinearMap = (ℝ ∙ k)ᗮ := by
  ext y
  constructor
  · rintro ⟨v,hv,rfl⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    change inner ℝ k (Q v)=0
    rw [← hp,Q.inner_map_map]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv
  · intro hy
    refine ⟨Q.symm y,?_,Q.apply_symm_apply y⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hy
    rwa [← Q.inner_map_map p (Q.symm y),Q.apply_symm_apply,hp]

/-- Restrict the ambient rotation, keeping the actual map on the
underlying vectors instead of choosing new frames on the hyperplanes. -/
def hyperplaneIsometry (Q : V ≃ₗᵢ[ℝ] V) {p k : V} (h : Q p=k) :
    (ℝ ∙ p)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ k)ᗮ :=
  (Q.submoduleMap ((ℝ ∙ p)ᗮ)).trans
    (LinearIsometryEquiv.ofEq _ _ (map_normal_hyperplane Q h))

theorem hyperplaneIsometry_apply (Q : V ≃ₗᵢ[ℝ] V) {p k : V} (h : Q p=k) (w : (ℝ ∙ p)ᗮ) :
    (hyperplaneIsometry Q h w : V) = Q (w:V) := rfl

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem chainOperator_smoothAt (u : ℕ → X → V) (x : X) (N : ℕ)
    (smooth : ∀ j, ContDiffAt ℝ ∞ (u j) x) (unit : ∀ j, ‖u j x‖=1)
    (close : ∀ j, ‖u j x-u (j+1) x‖<1) :
    ContDiffAt ℝ ∞ (fun y => chainOperator (fun j => u j y) N) x := by
  induction N with
  | zero => exact contDiffAt_const
  | succ j ih =>
    have hd := (denominator_pos _ _ (unit j) (unit (j+1))
      (close_not_antipodal (unit j) (close j))).ne'
    exact (rotation_contDiffAt (smooth j) (smooth (j+1)) hd).clm_comp ih

end Rotations

section BundleTransport

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] {V : K → Type*}
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]

/-- Choose the times before taking any particular fiber. Both endpoint
identifications are literal restrictions of a product of ambient isometries. -/
theorem transport_unit_homotopy (u : unitInterval → (x : K) → V x)
    (hu : ∀ s x, ‖u s x‖=1)
    (hc : Continuous (fun z : (unitInterval × unitInterval) × K =>
      ‖u z.1.1 z.2-u z.1.2 z.2‖)) :
    ∃ (t : ℕ → unitInterval) (N : ℕ), t 0=0 ∧ t N=1 ∧ Monotone t ∧
      (∀ j x, ‖u (t j) x-u (t (j+1)) x‖<1) ∧
      ∀ x : K, let Q := rotationChain (fun j => u (t j) x) N
               Q (u 0 x)=u 1 x ∧
               ∃ B : (ℝ ∙ u 0 x)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ u 1 x)ᗮ,
                 ∀ w, (B w : V x) = chainOperator (fun j => u (t j) x) N (w:V x) := by
  obtain ⟨t,N,h0,h1,mono,close⟩ := compact_unit_mesh u hc
  refine ⟨t,N,h0,h1,mono,close,?_⟩
  intro x
  let path := fun j => u (t j) x
  have unit : ∀ j, ‖path j‖=1 := fun j => hu _ _
  have near : ∀ j, ‖path j-path (j+1)‖<1 := fun j => close j x
  have send : rotationChain path N (u 0 x) = u 1 x := by
    simpa only [path,h0,h1] using rotationChain_unit path N unit near
  refine ⟨send,hyperplaneIsometry _ send,?_⟩
  intro w
  rw [hyperplaneIsometry_apply,chainOperator_isometry path N unit near] <;> rfl

end BundleTransport

section Readings

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Right-inverse vector for one specified scalar row, in the ambient
metric. In particular it is perpendicular to the kernel of that row. -/
def normalVector (l : V →L[ℝ] ℝ) : V := HeldSplitting.lift (innerSL ℝ) l 1

def normalUnit (l : V →L[ℝ] ℝ) : V := ‖normalVector l‖⁻¹ • normalVector l

theorem normalVector_spec (l : V →L[ℝ] ℝ) (onto : Surjective l) :
    l (normalVector l)=1 ∧ ∀ v, l v=0 → inner ℝ (normalVector l) v=0 :=
  HeldSplitting.lift_spec _ _ (fun v hv => by
    change 0 < inner ℝ v v
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hv)) onto 1

theorem normalVector_ne_zero (l : V →L[ℝ] ℝ) (onto : Surjective l) : normalVector l≠0 := by
  intro h
  have h1 := (normalVector_spec l onto).1
  rw [h,map_zero] at h1
  exact zero_ne_one h1

theorem normalUnit_norm (l : V →L[ℝ] ℝ) (onto : Surjective l) : ‖normalUnit l‖=1 := by
  have hr := norm_pos_iff.mpr (normalVector_ne_zero l onto)
  rw [normalUnit,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),inv_mul_cancel₀ hr.ne']

/-- The normal unit is taken with respect to the prescribed fiber metric.
Its hyperplane is the entire zero set of the actual last reading. -/
theorem normalUnit_orthogonal (l : V →L[ℝ] ℝ) (onto : Surjective l) :
    (ℝ ∙ normalUnit l)ᗮ = l.ker := by
  obtain ⟨hr,horth⟩ := normalVector_spec l onto
  have hp := norm_pos_iff.mpr (normalVector_ne_zero l onto)
  ext v
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  change inner ℝ (normalUnit l) v=0 ↔ l v=0
  rw [normalUnit,real_inner_smul_left,mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact ((inv_ne_zero hp.ne') h).elim
    · have hz : l (v-(l v) • normalVector l)=0 := by rw [map_sub,map_smul,hr,smul_eq_mul,mul_one,sub_self]
      have hval := horth _ hz
      rw [inner_sub_right,real_inner_smul_right,h,real_inner_self_eq_norm_sq,zero_sub,neg_eq_zero] at hval
      exact (mul_eq_zero.mp hval).resolve_right (pow_ne_zero _ hp.ne')
  · exact fun h => Or.inr (horth v h)

/-- Move the final named value to the last factor. This coordinate
permutation does not use an inner product on the source kernel. -/
def appendLine (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (j : ℕ) : ((W × (Fin j → ℝ)) × ℝ) ≃L[ℝ] (W × (Fin (j+1) → ℝ)) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun a => (a.1.1,Fin.snoc (α := fun _ => ℝ) a.1.2 a.2)
    invFun := fun a => ((a.1,Fin.init a.2),a.2 (Fin.last j))
    left_inv := by
      rintro ⟨⟨v,b⟩,r⟩
      simp only [Fin.init_snoc,Fin.snoc_last]
    right_inv := by
      rintro ⟨v,b⟩
      change (v, Fin.snoc (α := fun _ => ℝ) (Fin.init b) (b (Fin.last j))) = (v, b)
      rw [Fin.snoc_init_self]
    map_add' := by
      intro a b
      apply Prod.ext
      · rfl
      · funext i
        change Fin.snoc (α := fun _ => ℝ) (a.1.2+b.1.2) (a.2+b.2) i =
          Fin.snoc (α := fun _ => ℝ) a.1.2 a.2 i + Fin.snoc (α := fun _ => ℝ) b.1.2 b.2 i
        refine Fin.lastCases ?_ (fun k => ?_) i <;> simp
    map_smul' := by
      intro c a
      apply Prod.ext
      · rfl
      · funext i
        change Fin.snoc (α := fun _ => ℝ) (c • a.1.2) (c • a.2) i =
          c • Fin.snoc (α := fun _ => ℝ) a.1.2 a.2 i
        refine Fin.lastCases ?_ (fun k => ?_) i <;> simp }

/-- Read the final slot of a splitting in the ambient space. -/
def splitRow (e : (W × ℝ) ≃L[ℝ] V) : V →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ W ℝ).comp e.symm.toContinuousLinearMap

theorem splitRow_surjective (e : (W × ℝ) ≃L[ℝ] V) : Surjective (splitRow e) := by
  intro r
  refine ⟨e (0,r),?_⟩
  change (e.symm (e (0,r))).2=r
  rw [e.symm_apply_apply]

/-- Identify the remaining summand with the kernel of the last reading,
retaining the original ambient stress under this equivalence. -/
def splitHyperplane (e : (W × ℝ) ≃L[ℝ] V) : W ≃L[ℝ] (splitRow e).ker :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun w => ⟨e (w,0),by
      change (e.symm (e (w,0))).2=0
      rw [e.symm_apply_apply]⟩
    invFun := fun v => (e.symm v.val).1
    left_inv := fun w => congrArg Prod.fst (e.symm_apply_apply (w,0))
    right_inv := by
      intro v
      apply Subtype.ext
      change e ((e.symm v.val).1,0)=v.val
      have hv : (e.symm v.val).2=0 := v.property
      rw [← hv]
      exact e.apply_symm_apply v.val
    map_add' := by
      intro w v
      apply Subtype.ext
      change e (w+v,0)=e (w,0)+e (v,0)
      rw [← map_add]
      congr 1 <;> simp
    map_smul' := by
      intro c w
      apply Subtype.ext
      change e (c • w,0)=c • e (w,0)
      rw [← map_smul]
      congr 1 <;> simp }

def splitNormal (e : (W × ℝ) ≃L[ℝ] V) :
    W ≃L[ℝ] (ℝ ∙ normalUnit (splitRow e))ᗮ :=
  (splitHyperplane e).trans (LinearIsometryEquiv.ofEq _ _
    (normalUnit_orthogonal _ (splitRow_surjective e)).symm).toContinuousLinearEquiv

theorem splitNormal_apply (e : (W × ℝ) ≃L[ℝ] V) (w : W) :
    (splitNormal e w : V) = e (w,0) := rfl

variable {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']

/-- Cancel precisely one line by restricting the product of rotations
to the two genuine reading hyperplanes. -/
def cancelAlong (e : (W × ℝ) ≃L[ℝ] V) (f : (W' × ℝ) ≃L[ℝ] V)
    (Q : V ≃ₗᵢ[ℝ] V) (send : Q (normalUnit (splitRow e))=normalUnit (splitRow f)) :
    W ≃L[ℝ] W' :=
  ((splitNormal e).trans (hyperplaneIsometry Q send).toContinuousLinearEquiv).trans (splitNormal f).symm

theorem cancelAlong_original (e : (W × ℝ) ≃L[ℝ] V) (f : (W' × ℝ) ≃L[ℝ] V)
    (Q : V ≃ₗᵢ[ℝ] V) (send : Q (normalUnit (splitRow e))=normalUnit (splitRow f)) (w : W) :
    f (cancelAlong e f Q send w,0) = Q (e (w,0)) := by
  let y := hyperplaneIsometry Q send (splitNormal e w)
  have eq := congrArg (fun v : (ℝ ∙ normalUnit (splitRow f))ᗮ => (v:V))
    ((splitNormal f).apply_symm_apply y)
  exact eq

end Readings

section MetricCoordinates

variable {A X : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- In a material trivialization the metric itself varies. These
formulas retain it in the two rank-one operators. -/
def displaySkew (G : A →L[ℝ] (A →L[ℝ] ℝ)) (p k : A) : A →L[ℝ] A :=
  (G p).smulRight k - (G k).smulRight p

def displayRotation (G : A →L[ℝ] (A →L[ℝ] ℝ)) (p k : A) : A →L[ℝ] A :=
  let D := displaySkew G p k
  ContinuousLinearMap.id ℝ A + D + (1+G p k)⁻¹ • D.comp D

def displayChain (G : A →L[ℝ] (A →L[ℝ] ℝ)) (u : ℕ → A) : ℕ → A →L[ℝ] A
  | 0 => ContinuousLinearMap.id ℝ A
  | j+1 => (displayRotation G (u j) (u (j+1))).comp (displayChain G u j)

theorem displayRotation_smoothAt (G : X → A →L[ℝ] (A →L[ℝ] ℝ)) (p k : X → A) (x : X)
    (hG : ContDiffAt ℝ ∞ G x) (hp : ContDiffAt ℝ ∞ p x) (hk : ContDiffAt ℝ ∞ k x)
    (hd : 1+G x (p x) (k x)≠0) :
    ContDiffAt ℝ ∞ (fun y => displayRotation (G y) (p y) (k y)) x := by
  let S := ContinuousLinearMap.smulRightL ℝ A A
  have hsk : ContDiffAt ℝ ∞ (fun y => displaySkew (G y) (p y) (k y)) x :=
    ((S.contDiff.contDiffAt.comp x (hG.clm_apply hp)).clm_apply hk).sub
      ((S.contDiff.contDiffAt.comp x (hG.clm_apply hk)).clm_apply hp)
  have den := (contDiffAt_const.add ((hG.clm_apply hp).clm_apply hk)).inv hd
  exact (contDiffAt_const.add hsk).add (den.smul (hsk.clm_comp hsk))

theorem displayChain_smoothAt (G : X → A →L[ℝ] (A →L[ℝ] ℝ)) (u : ℕ → X → A) (x : X)
    (hG : ContDiffAt ℝ ∞ G x) (hu : ∀ j, ContDiffAt ℝ ∞ (u j) x)
    (hd : ∀ j, 1+G x (u j x) (u (j+1) x)≠0) (N : ℕ) :
    ContDiffAt ℝ ∞ (fun y => displayChain (G y) (fun j => u j y) N) x := by
  induction N with
  | zero => exact contDiffAt_const
  | succ j ih => exact (displayRotation_smoothAt G _ _ x hG (hu j) (hu (j+1)) (hd j)).clm_comp ih

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem displaySkew_original (e : A ≃L[ℝ] V) (G : A →L[ℝ] (A →L[ℝ] ℝ))
    (hG : ∀ v w, inner ℝ (e v) (e w)=G v w) (p k v : A) :
    e (displaySkew G p k v) = skew (e p) (e k) (e v) := by
  change e (G p v • k-G k v • p) = inner ℝ (e p) (e v) • e k-inner ℝ (e k) (e v) • e p
  rw [map_sub,map_smul,map_smul,hG,hG]

theorem displayRotation_original (e : A ≃L[ℝ] V) (G : A →L[ℝ] (A →L[ℝ] ℝ))
    (hG : ∀ v w, inner ℝ (e v) (e w)=G v w) (p k v : A) :
    e (displayRotation G p k v) = rotation (e p) (e k) (e v) := by
  change e (v + displaySkew G p k v + (1+G p k)⁻¹ • displaySkew G p k (displaySkew G p k v)) =
    e v + skew (e p) (e k) (e v) + (1+inner ℝ (e p) (e k))⁻¹ • skew (e p) (e k) (skew (e p) (e k) (e v))
  rw [map_add,map_add,map_smul,displaySkew_original e G hG,displaySkew_original e G hG,
    displaySkew_original e G hG,hG]

theorem displayChain_original (e : A ≃L[ℝ] V) (G : A →L[ℝ] (A →L[ℝ] ℝ))
    (hG : ∀ v w, inner ℝ (e v) (e w)=G v w) (u : ℕ → A) (v : A) (N : ℕ) :
    e (displayChain G u N v) = chainOperator (fun j => e (u j)) N (e v) := by
  induction N with
  | zero => rfl
  | succ j ih =>
    change e (displayRotation G (u j) (u (j+1)) (displayChain G u j v)) =
      rotation (e (u j)) (e (u (j+1))) (chainOperator (fun j => e (u j)) j (e v))
    rw [displayRotation_original e G hG,ih]

end MetricCoordinates

end CriticalEmbedding.Coefficients.FlagStarRows.HeldLine

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Bundle Matrix Manifold GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open Incidence Incidence.OldRows Incidence.OldClassification Incidence.FundedBaseline Incidence.MasterGroup
  Incidence.BaselineBlocks Incidence.FundedInventory Incidence.SharpBaseline Incidence.FundedGraph
  Incidence.PhysicalRegister Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding
  FundedInertia Continuation
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped AtlasParameterInstances Classical BigOperators Topology TensorProduct Bundle

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance relationsClosed {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] : IsClosed (symmetricSquareRelations A : Set (A ⊗[ℝ] A)) :=
  Submodule.closed_of_finiteDimensional _

private local instance squareNorm {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] : NormedAddCommGroup (SymmetricSquare A) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations A)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {n : ℕ} {pos : 0<n}

local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I M)
local notation "S" => SymmetricSquare E
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup S)
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ S)
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ S)

variable (b : Module.Basis (Fin n) ℝ E)
  (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
  (D : NativeInventory I M n pos) {Nmin : Fin 2 → ℕ}
  (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin) (m : MasterChoices n)
  (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ)
  (δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} (ε : ℝ)

local notation "Hold" => originalIntegerHeld D raw z m ρ θ d ds δ C code ε
local notation "Native" => VectorBundleCore.Fiber (NativeStress.core (I := I) b (id : M → M) continuous_id)
local notation "actual" => NativeStress.fiberEquiv (I := I) b (id : M → M) continuous_id
local notation "Small" => (Fin D.beforePulse → ℝ)

private def nativeMetric : RiemannianBundle Native :=
  ⟨(NativeStress.continuousMetric g b (id : M → M) continuous_id).toRiemannianMetric⟩

private local instance finiteNative (x : ℝ × M) : FiniteDimensional ℝ (Native x) :=
  VectorBundle.finiteDimensional ℝ (StressCoordinateModel n) Native x

/-- One global reference angle and pulse for the entire material base. -/
def heldReferenceMark (n : ℕ) {lo hi : ℝ} (closed : lo≤hi) (x : M) : PaidMark n M lo hi :=
  (x,0,⟨lo,le_rfl,closed⟩)

/-- Move just the last named scalar outside the other slots, then
identify the result with the actual full stress at the material foot. -/
def originalLastSplit (mark : PaidMark n M lo hi) (onto : Surjective (Hold mark)) :
    (((Hold mark).ker × Small) × ℝ) ≃L[ℝ] Native (0,mark.1) :=
  ((HeldLine.appendLine (Hold mark).ker D.beforePulse).trans
    (originalHeldSplit g D raw z m ρ θ d ds δ C code ε mark onto)).trans (actual (0,mark.1)).symm

/-- In material coordinates this is the last genuine row of the
uncut original held matrix, including its solved measuring coupling. -/
theorem originalLastSplit_read (mark : PaidMark n M lo hi) (onto : Surjective (Hold mark))
    (v : Native (0,mark.1)) :
    letI : RiemannianBundle Native := nativeMetric b g
    HeldLine.splitRow (originalLastSplit b g D raw z m ρ θ d ds δ C code ε mark onto) v =
      Hold mark (actual (0,mark.1) v) (Fin.last D.beforePulse) := by
  letI : RiemannianBundle Native := nativeMetric b g
  let full := originalHeldSplit g D raw z m ρ θ d ds δ C code ε mark onto
  have read := HeldSplitting.split_readings (stressMetricCLM g mark.1) (Hold mark)
    (stressMetricForm_pos g mark.1) onto (full.symm (actual (0,mark.1) v))
  change Hold mark (full (full.symm (actual (0,mark.1) v))) = (full.symm (actual (0,mark.1) v)).2 at read
  rw [full.apply_symm_apply] at read
  exact congrFun read.symm (Fin.last D.beforePulse)

/-- At a moving mark the normal is defined by the actual final row.
The second mark is the one common material reference chosen above. -/
theorem originalLastSplit_close (mark : PaidMark n M lo hi)
    (onto : ∀ y : PaidMark n M lo hi, Surjective (Hold y)) :
    letI : RiemannianBundle Native := nativeMetric b g
    let ref := heldReferenceMark n (mark.2.2.property.1.trans mark.2.2.property.2) mark.1
    let a := originalLastSplit b g D raw z m ρ θ d ds δ C code ε mark (onto mark)
    let f : (((Hold ref).ker × Small) × ℝ) ≃L[ℝ] Native (0,mark.1) :=
      originalLastSplit b g D raw z m ρ θ d ds δ C code ε ref (onto ref)
    let u := HeldLine.normalUnit (HeldLine.splitRow a)
    let v := HeldLine.normalUnit (HeldLine.splitRow f)
    ‖u‖=1 ∧ ‖v‖=1 ∧
      (‖u-v‖<1 → ∃ c : ((Hold mark).ker × Small) ≃L[ℝ] ((Hold ref).ker × Small),
        ∀ w, f (c w,0) = Installation.PulseRotation.rotation u v (a (w,0))) := by
  letI : RiemannianBundle Native := nativeMetric b g
  dsimp only
  let ref := heldReferenceMark n (mark.2.2.property.1.trans mark.2.2.property.2) mark.1
  let a := originalLastSplit b g D raw z m ρ θ d ds δ C code ε mark (onto mark)
  let f : (((Hold ref).ker × Small) × ℝ) ≃L[ℝ] Native (0,mark.1) :=
    originalLastSplit b g D raw z m ρ θ d ds δ C code ε ref (onto ref)
  let u := HeldLine.normalUnit (HeldLine.splitRow a)
  let v := HeldLine.normalUnit (HeldLine.splitRow f)
  have hu : ‖u‖=1 := HeldLine.normalUnit_norm _ (HeldLine.splitRow_surjective a)
  have hv : ‖v‖=1 := HeldLine.normalUnit_norm _ (HeldLine.splitRow_surjective f)
  refine ⟨hu,hv,?_⟩
  intro close
  have hd := (Installation.PulseRotation.denominator_pos u v hu hv (HeldLine.close_not_antipodal hu close)).ne'
  let Q := Installation.PulseRotation.lineRotation u v
  have eq := Installation.PulseRotation.rotation_eq_lineRotation u v hu hv hd
  have rotate_apply (p : Native (0,mark.1)) : Installation.PulseRotation.rotation u v p = Q p :=
    congrArg (fun T : Native (0,mark.1) →L[ℝ] Native (0,mark.1) => T p) eq
  have send : Q u=v := (rotate_apply u).symm.trans (Installation.PulseRotation.rotation_sends_held u v hu hv hd)
  refine ⟨HeldLine.cancelAlong a f Q send,?_⟩
  intro w
  let p : Native (0,mark.1) := a (w,0)
  calc
    f (HeldLine.cancelAlong a f Q send w,0) = Q p := HeldLine.cancelAlong_original a f Q send w
    _ = Installation.PulseRotation.rotation u v p := (rotate_apply p).symm

#print axioms HeldLine.transport_unit_homotopy
#print axioms HeldLine.displayChain_original
#print axioms originalLastSplit_read
#print axioms originalLastSplit_close

end CriticalEmbedding.Coefficients.FlagStarRows
