import CriticalEmbedding.Coefficients.NonpolarCoefficientHomotopy
import CriticalEmbedding.Coefficients.AngularPolynomialApproximation
import Mathlib.Topology.Homotopy.Equiv

/-! # The common equator in the small and enlarged root incidence

A mark stores the angle and the unoriented left line through its actual
orthogonal projection. The corresponding four-column height projections
are included in the same compact image. Nonpolar incidence uses the full
coefficient spheres, permits low-rank matrices, and retains the marked
held-kernel equation. The small incidence is the zero polynomial slice.
-/

noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped Classical ContDiff Topology BigOperators InnerProductSpace

namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open Stress AngularPolynomial Incidence.OldRows Incidence.FundedGraph

variable {n : ℕ} {E V J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype J]

local notation "Angles" => Torus (n/20)
local notation "EC" => EnergyColumnSpace E
local notation "Coeffs" => (OldLine n → EC)
local notation "Polys" => (J → V →L[ℝ] E)

variable (A : Matrix (OldLine n) (Fin (n/20)) ℤ)

theorem angular_column_nonzero (θ : Angles) (i : OldLine n) : integerEnergyValue A θ i≠0 := by
  exact fun h => fourHarmonicColumn_ne_zero (markedIntegerAngle (A i) θ) (accelerationEnergyCoordinates.injective
    (h.trans (map_zero accelerationEnergyCoordinates).symm))

theorem angular_column_continuous (i : OldLine n) : Continuous (fun θ : Angles => integerEnergyValue A θ i) := by
  have angle : Continuous (fun θ : Angles => markedIntegerAngle (A i) θ) := by
    unfold markedIntegerAngle
    fun_prop
  have harmonic : Continuous fourHarmonicColumn := by
    let h (x : Real.Angle) : Fin 4 → ℝ := ![x.cos,x.sin,((2:ℕ) • x).cos,((2:ℕ) • x).sin]
    have twice : Continuous (fun x : Real.Angle => (2 : ℕ) • x) := by
      have diag : Continuous (fun x : Real.Angle => (x,x)) := continuous_id.prodMk continuous_id
      have add : Continuous (fun p : Real.Angle × Real.Angle => p.1 + p.2) := continuous_add
      have same : (fun x : Real.Angle => (2 : ℕ) • x) =
          (fun p : Real.Angle × Real.Angle => p.1 + p.2) ∘ (fun x : Real.Angle => (x,x)) :=
        funext fun x => two_nsmul x
      rw [same]
      exact add.comp diag
    have hc : Continuous h := continuous_pi fun j => by
      fin_cases j
      · exact Real.Angle.continuous_cos
      · exact Real.Angle.continuous_sin
      · exact Real.Angle.continuous_cos.comp twice
      · exact Real.Angle.continuous_sin.comp twice
    let toColumn : (Fin 4 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
    have same : fourHarmonicColumn = toColumn ∘ h := by
      funext x
      apply PiLp.ext
      intro j
      fin_cases j <;> simp only [Function.comp_apply,toColumn,h,fourHarmonicColumn,
        PiLp.coe_symm_continuousLinearEquiv] <;> rfl
    rw [same]
    exact toColumn.continuous.comp hc
  exact accelerationEnergyCoordinates.toContinuousLinearEquiv.continuous.comp (harmonic.comp angle)

theorem riesz_continuous : Continuous (fun z : E × FourEnergy => heightRieszColumns z.1 z.2) := by
  let coordinates (z : E × FourEnergy) (i : Fin 4) : E :=
    inner ℝ (EuclideanSpace.basisFun (Fin 4) ℝ i) z.2 • z.1
  have hc : Continuous coordinates := continuous_pi fun i =>
    (continuous_const.inner continuous_snd).smul continuous_fst
  let toColumns : (Fin 4 → E) ≃L[ℝ] EnergyColumnSpace E :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => E)).symm
  have same : (fun z : E × FourEnergy => heightRieszColumns z.1 z.2) = toColumns ∘ coordinates := by
    funext z
    exact PiLp.ext fun i => rfl
  rw [same]
  exact toColumns.continuous.comp hc

abbrev UnitLeft (E : Type*) [NormedAddCommGroup E] := Metric.sphere (0:E) 1

abbrev ProjectorData (n : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Torus (n/20) × (E →L[ℝ] E) × (OldLine n → EnergyColumnSpace E →L[ℝ] EnergyColumnSpace E)

def record (θ : Angles) (l : E) : ProjectorData n E :=
  (θ,lineMap l,fun i => physicalAxis l (integerEnergyValue A θ i))

def projectiveMarkSet : Set (ProjectorData n E) :=
  range (fun x : Angles × UnitLeft E => record A x.1 (x.2 : E))

abbrev ProjectiveMark := projectiveMarkSet (E := E) A

theorem left_ne_zero (l : UnitLeft E) : (l:E)≠0 := by
  have h : ‖(l:E)‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using l.property
  exact norm_ne_zero_iff.mp (h.trans_ne one_ne_zero)

theorem mark_record_continuous : Continuous (fun x : Angles × UnitLeft E => record A x.1 (x.2 : E)) := by
  let l (x : Angles × UnitLeft E) := (x.2:E)
  have hl : Continuous l := continuous_subtype_val.comp continuous_snd
  have first : Continuous (fun x : Angles × UnitLeft E => lineMap (l x)) :=
    continuous_iff_continuousAt.mpr fun x => (lineMap_continuousAt (l x) (left_ne_zero x.2)).comp hl.continuousAt
  refine continuous_fst.prodMk (first.prodMk (continuous_pi ?_))
  intro i
  let u (x : Angles × UnitLeft E) := heightRieszColumns (l x) (integerEnergyValue A x.1 i)
  have h : Continuous u := riesz_continuous.comp (hl.prodMk ((angular_column_continuous A i).comp continuous_fst))
  exact continuous_iff_continuousAt.mpr fun x => (lineMap_continuousAt (u x) (riesz_ne_zero (l x) _
    (left_ne_zero x.2) (angular_column_nonzero A x.1 i))).comp h.continuousAt

private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

instance compactProjectiveMark : CompactSpace (ProjectiveMark (E := E) A) :=
  isCompact_iff_compactSpace.mp (isCompact_range (mark_record_continuous (E := E) A))

def markOf (θ : Angles) (l : UnitLeft E) : ProjectiveMark (E := E) A := ⟨record A θ l,⟨(θ,l),rfl⟩⟩

theorem mark_quotient : Topology.IsQuotientMap (fun x : Angles × UnitLeft E => markOf A x.1 x.2) :=
  Topology.IsQuotientMap.of_surjective_continuous (by
    rintro ⟨_,⟨x,rfl⟩⟩
    exact ⟨x,rfl⟩) ((mark_record_continuous A).subtype_mk _)

theorem lineMap_range (l : E) (hl : l≠0) : (lineMap l).range=Submodule.span ℝ {l} := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨_,(lineMap_apply l v).symm⟩
  · apply Submodule.span_le.mpr
    intro x hx
    have hx' : x=l := Set.mem_singleton_iff.mp hx
    subst x
    refine ⟨l,?_⟩
    change lineMap l l = l
    rw [lineMap_apply l l,div_self (real_inner_self_pos.mpr hl).ne',one_smul]

/-- The recorded topology is the projective one: its quotient identifies
precisely the two unit lifts of each line at one angle. -/
theorem mark_eq_iff (θ η : Angles) (l l' : UnitLeft E) :
    markOf A θ l=markOf A η l' ↔ θ=η ∧ Submodule.span ℝ {(l:E)}=Submodule.span ℝ {(l':E)} := by
  constructor
  · intro h
    have hp := congrArg (fun x : ProjectiveMark (E := E) A => x.val.2.1) h
    change lineMap (l:E)=lineMap (l':E) at hp
    exact ⟨congrArg (fun x : ProjectiveMark (E := E) A => x.val.1) h,
      (lineMap_range _ (left_ne_zero l)).symm.trans ((congrArg (fun P : E →L[ℝ] E => P.range) hp).trans (lineMap_range _ (left_ne_zero l')))⟩
  · rintro ⟨rfl,hs⟩
    have mem : (l':E)∈Submodule.span ℝ {(l:E)} := by rw [hs]; exact Submodule.mem_span_singleton_self _
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
    have cn : c≠0 := by rintro rfl; exact left_ne_zero l' (hc.symm.trans (zero_smul _ _))
    apply Subtype.ext
    change record A θ (l:E)=record A θ (l':E)
    rw [← hc]
    unfold record
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rfl
    · exact (lineMap_scale c cn _ (left_ne_zero l)).symm
    · funext i
      exact (physicalAxis_scale _ _ c cn (left_ne_zero l) (angular_column_nonzero A θ i)).symm

theorem chart_projected_height (l : E) (r : FourEnergy) (hl : l≠0) (hr : r≠0)
    (τ : ℝ) (a : EC) :
    lineMap l (energyColumnOperator (flatten τ (physicalAxis l r) a) r)=τ • lineMap l (energyColumnOperator a r) := by
  rw [lineMap_apply,lineMap_apply,physical_height_scaled l r hl hr,smul_smul]
  congr 1
  ring

variable (kernel : Torus (n/20) → Submodule ℝ V) (row : Torus (n/20) → OldLine n → V →L[ℝ] ℝ)
  (c : J → Frequency (n/20) →₀ ℂ) (radius : OldLine n → ℝ)

def angularPolynomialValue (u : Polys) (θ : Angles) : V →L[ℝ] E :=
  ∑ j, realPolynomial (c j) θ • u j

def sectionValue (θ : Angles) (a : Coeffs) (u : Polys) (Q : V) : E :=
  (∑ i, row θ i Q • energyColumnOperator (a i) (integerEnergyValue A θ i))+
    angularPolynomialValue c u θ Q

local notation "Mk" => ProjectiveMark (E := E) A

/-- Projecting onto the unoriented line is equivalent to the scalar
equation with either unit Riesz lift. -/
theorem root_lift_iff (θ : Angles) (l : UnitLeft E) (a : Coeffs) (u : Polys) (Q : V) :
    (markOf A θ l).val.2.1 (sectionValue A row c θ a u Q)=0 ↔ inner ℝ (l:E) (sectionValue A row c θ a u Q)=0 := by
  change lineMap _ _=0 ↔ _
  constructor
  · intro h
    have eq := lineMap_preserves_height (l:E) (sectionValue A row c θ a u Q) (left_ne_zero l)
    rw [h,inner_zero_right] at eq
    exact eq.symm
  · intro h
    rw [lineMap_apply,h,zero_div,zero_smul]

def changeColumns (τ : ℝ) (k : Mk) (a : Coeffs) : Coeffs :=
  fun i => flatten τ (k.val.2.2 i) (a i)

theorem sectionValue_scales (τ : ℝ) (k : Mk) (a : Coeffs) (u : Polys) (Q : V) :
    k.val.2.1 (sectionValue A row c k.val.1 (changeColumns A τ k a) (τ • u) Q)=
      τ • k.val.2.1 (sectionValue A row c k.val.1 a u Q) := by
  obtain ⟨⟨θ,l⟩,hk⟩ := k.property
  have h (i : OldLine n) : lineMap (l:E) (energyColumnOperator
      (changeColumns A τ k a i) (integerEnergyValue A θ i))=
      τ • lineMap (l:E) (energyColumnOperator (a i) (integerEnergyValue A θ i)) := by
    change lineMap _ (energyColumnOperator (flatten τ (k.val.2.2 i) (a i)) _)=_
    rw [← hk]
    exact chart_projected_height _ _ (left_ne_zero l) (angular_column_nonzero A θ i) τ _
  have eval : angularPolynomialValue c (τ • u) θ Q=τ • angularPolynomialValue c u θ Q := by
    simp only [angularPolynomialValue,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
      Pi.smul_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact smul_comm _ _ _
  change k.val.2.1 ((∑ i, row k.val.1 i Q • energyColumnOperator
    (changeColumns A τ k a i) (integerEnergyValue A k.val.1 i))+angularPolynomialValue c (τ • u) k.val.1 Q)=_
  have θeq : k.val.1=θ := congrArg Prod.fst hk.symm
  have Leq : k.val.2.1=lineMap (l:E) := congrArg (fun v : ProjectorData n E => v.2.1) hk.symm
  simp only [sectionValue,θeq,Leq,eval,map_add,map_sum,map_smul,smul_add,Finset.smul_sum,h]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact smul_comm _ _ _

abbrev IncidenceData := Mk × Coeffs × Polys

/-- The full nonpolar incidence before the exceptional parameter deletion. -/
def admissible (x : IncidenceData (E := E) (V := V) (J := J) A) : Prop :=
  (∀ i, ‖x.2.1 i‖=radius i ∧ x.2.1 i-x.1.val.2.2 i (x.2.1 i)≠0) ∧
  ∀ Q∈kernel x.1.val.1, x.1.val.2.1 (sectionValue A row c x.1.val.1 x.2.1 x.2.2 Q)=0

abbrev NonpolarIncidence := {x : IncidenceData (E := E) (V := V) (J := J) A // admissible A kernel row c radius x}

local notation "Inc" => NonpolarIncidence (E := E) A kernel row c radius

def homotopy (τ : unitInterval) (x : Inc) : Inc := by
  let k := x.val.1
  let a := x.val.2.1
  let u := x.val.2.2
  refine ⟨(k,changeColumns A τ k a,(τ:ℝ) • u),?_,?_⟩
  · intro i
    obtain ⟨⟨θ,l⟩,hk⟩ := k.property
    have eq : k.val.2.2 i=physicalAxis (l:E) (integerEnergyValue A θ i) :=
      congrArg (fun v : ProjectorData n E => v.2.2 i) hk.symm
    have h := x.property.1 i
    have hn : a i-physicalAxis (l:E) (integerEnergyValue A θ i) (a i)≠0 := by simpa only [← eq] using h.2
    change ‖flatten τ (k.val.2.2 i) (a i)‖=radius i ∧
      flatten τ (k.val.2.2 i) (a i)-k.val.2.2 i (flatten τ (k.val.2.2 i) (a i))≠0
    rw [eq]
    have nz := riesz_ne_zero (l:E) _ (left_ne_zero l) (angular_column_nonzero A θ i)
    exact ⟨(energy_sphere_preserved _ _ (left_ne_zero l) (angular_column_nonzero A θ i) τ _ hn).trans h.1,
      flatten_nonpolar τ _ _ (lineMap_idem _ _ nz) hn⟩
  · intro Q hQ
    change Q ∈ kernel k.val.1 at hQ
    have zeroAt : k.val.2.1 (sectionValue A row c k.val.1 a u Q)=0 := x.property.2 Q hQ
    calc
      _ = (τ:ℝ) • k.val.2.1 (sectionValue A row c k.val.1 a u Q) := sectionValue_scales A row c τ k a u Q
      _ = (τ:ℝ) • (0:E) := congrArg (fun w : E => (τ:ℝ) • w) zeroAt
      _ = 0 := by simp

def Equator (x : Inc) : Prop := (∀ i, x.val.1.val.2.2 i (x.val.2.1 i)=0) ∧ x.val.2.2=0
def Small (x : Inc) : Prop := x.val.2.2=0

theorem continuous_homotopy : Continuous (fun z : unitInterval × Inc => homotopy A kernel row c radius z.1 z.2) := by
  apply Continuous.subtype_mk
  let K := fun z : unitInterval × Inc => z.2.val.1
  let F := fun z : unitInterval × Inc => z.2.val.2.1
  let U := fun z : unitInterval × Inc => z.2.val.2.2
  have ht : Continuous (fun z : unitInterval × Inc => (z.1:ℝ)) := continuous_subtype_val.comp continuous_fst
  have hk : Continuous K := continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have hf : Continuous F := continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
  have hu : Continuous U := continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
  refine hk.prodMk ((continuous_pi fun i => ?_).prodMk (ht.smul hu))
  apply continuous_iff_continuousAt.mpr
  intro z
  have hp : Continuous (fun w : unitInterval × Inc => (K w).val.2.2 i) :=
    (continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp hk)))
  have hv : Continuous (fun w : unitInterval × Inc => F w i) := (continuous_apply i).comp hf
  let arg (w : unitInterval × Inc) : ℝ × (EC →L[ℝ] EC) × EC :=
    ((w.1:ℝ),(K w).val.2.2 i,F w i)
  have harg : ContinuousAt arg z := ht.continuousAt.prodMk (hp.continuousAt.prodMk hv.continuousAt)
  change ContinuousAt (fun w : unitInterval × Inc => flatten (w.1:ℝ) ((K w).val.2.2 i) (F w i)) z
  exact ContinuousAt.comp (f := arg) (g := fun y : ℝ × (EC →L[ℝ] EC) × EC => flatten y.1 y.2.1 y.2.2)
    (x := z) (flatten_continuousAt (z.1:ℝ) ((K z).val.2.2 i) (F z i) (z.2.property.1 i).2) harg

theorem homotopy_one (x : Inc) : homotopy A kernel row c radius 1 x=x := by
  apply Subtype.ext
  change (x.val.1,changeColumns A (1:ℝ) x.val.1 x.val.2.1,(1:ℝ) • x.val.2.2) =
    (x.val.1,x.val.2.1,x.val.2.2)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rfl
  · exact funext fun _ => flatten_one _ _
  · exact one_smul _ _

theorem homotopy_zero (x : Inc) : Equator A kernel row c radius (homotopy A kernel row c radius 0 x) := by
  refine ⟨?_,zero_smul _ _⟩
  intro i
  obtain ⟨⟨θ,l⟩,hk⟩ := x.val.1.property
  let P := x.val.1.val.2.2 i
  have hi : P (P (x.val.2.1 i))=P (x.val.2.1 i) := by
    dsimp [P]
    rw [← hk]
    exact lineMap_idem _ _ (riesz_ne_zero (l:E) _ (left_ne_zero l) (angular_column_nonzero A θ i))
  exact (flatten_projection 0 P _ hi).trans (zero_smul _ _)

theorem homotopy_fixes (τ : unitInterval) (x : Inc) (hx : Equator A kernel row c radius x) :
    homotopy A kernel row c radius τ x=x := by
  apply Subtype.ext
  change (x.val.1,changeColumns A (τ:ℝ) x.val.1 x.val.2.1,(τ:ℝ) • x.val.2.2) =
    (x.val.1,x.val.2.1,x.val.2.2)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rfl
  · exact funext fun i => flatten_fixed _ _ _ (hx.1 i)
  · change (τ:ℝ) • x.val.2.2=x.val.2.2
    rw [hx.2,smul_zero]

theorem homotopy_small (τ : unitInterval) (x : Inc) (hx : Small A kernel row c radius x) :
    Small A kernel row c radius (homotopy A kernel row c radius τ x) := by
  change (τ:ℝ) • x.val.2.2=0
  rw [show x.val.2.2=0 from hx,smul_zero]

/-- The inclusion of the polynomial-zero incidence already gives
a homotopy equivalence before deleting the exceptional coefficients.
Both homotopies are literally the same on the small slice. -/
def small_inclusion_equiv : ContinuousMap.HomotopyEquiv
    {x : Inc // Small A kernel row c radius x} Inc where
  toFun := ⟨Subtype.val,continuous_subtype_val⟩
  invFun := ⟨fun x => ⟨homotopy A kernel row c radius 0 x,(homotopy_zero A kernel row c radius x).2⟩,
    ((continuous_homotopy (E := E) A kernel row c radius).comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  left_inv := ⟨{
    toFun := fun z => ⟨homotopy A kernel row c radius z.1 z.2.val,
      homotopy_small A kernel row c radius z.1 _ z.2.property⟩
    continuous_toFun := ((continuous_homotopy (E := E) A kernel row c radius).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    map_zero_left := fun _ => rfl
    map_one_left := fun x => Subtype.ext (homotopy_one A kernel row c radius x.val) }⟩
  right_inv := ⟨{
    toFun := fun z => homotopy A kernel row c radius z.1 z.2
    continuous_toFun := continuous_homotopy A kernel row c radius
    map_zero_left := fun _ => rfl
    map_one_left := homotopy_one A kernel row c radius }⟩

/-- The projection to the projective mark is fixed all along either
homotopy. Thus every coefficient system pulled back from that mark
has the same basepoint transport under these maps. -/
theorem homotopy_over_mark (τ : unitInterval) (x : Inc) :
    (homotopy A kernel row c radius τ x).val.1=x.val.1 := rfl

#print axioms mark_quotient
#print axioms mark_eq_iff
#print axioms sectionValue_scales
#print axioms continuous_homotopy
#print axioms homotopy_zero
#print axioms homotopy_fixes
#print axioms homotopy_small
#print axioms small_inclusion_equiv

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

