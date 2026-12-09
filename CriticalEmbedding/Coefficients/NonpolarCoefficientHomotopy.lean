import CriticalEmbedding.Coefficients.FixedSlowCompression
import CriticalEmbedding.Stress.NonpolarHeights

/-! # The height homotopy on the entire nonpolar energy sphere

Each label has its own rank-one projection onto its physical height
direction. The deformation multiplies that component by time and rescales
the nonzero transverse component to retain exactly the original norm.
The formula depends only on the unoriented height line.
-/

noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped Classical ContDiff Topology BigOperators InnerProductSpace

namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open Stress

section Coefficient

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Rank-one projection specified by an arbitrary nonzero lift of its line. -/
def lineMap (u : V) : V →L[ℝ] V :=
  (inner ℝ u u)⁻¹ • (innerSL ℝ u).smulRight u

theorem lineMap_apply (u v : V) : lineMap u v=(inner ℝ u v/inner ℝ u u) • u := by
  simp only [lineMap,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply,smul_smul,div_eq_inv_mul]

theorem lineMap_preserves_height (u v : V) (hu : u≠0) :
    inner ℝ u (lineMap u v)=inner ℝ u v := by
  rw [lineMap_apply,real_inner_smul_right,div_mul_cancel₀ _ (real_inner_self_pos.mpr hu).ne']

theorem lineMap_idem (u v : V) (hu : u≠0) : lineMap u (lineMap u v)=lineMap u v := by
  rw [lineMap_apply u (lineMap u v),lineMap_preserves_height u v hu,lineMap_apply u v]

theorem lineMap_scale (c : ℝ) (hc : c≠0) (u : V) (hu : u≠0) : lineMap (c • u)=lineMap u := by
  ext v
  rw [lineMap_apply,lineMap_apply,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_right,smul_smul]
  congr 1
  field_simp [(real_inner_self_pos.mpr hu).ne',hc] <;> ring

theorem lineMap_neg (u : V) : lineMap (-u)=lineMap u := by
  ext v
  simp [lineMap_apply,inner_neg_left,inner_neg_right,neg_smul,smul_neg]

theorem lineMap_orthogonal (u v : V) (hu : u≠0) : inner ℝ (lineMap u v) (v-lineMap u v)=0 := by
  nth_rw 1 [lineMap_apply]
  rw [real_inner_smul_left,inner_sub_right,lineMap_preserves_height u v hu,sub_self,mul_zero]

theorem lineMap_continuousAt (u : V) (hu : u≠0) : ContinuousAt (lineMap (V := V)) u := by
  have h := (continuousAt_id.inner continuousAt_id : ContinuousAt (fun v : V => inner ℝ v v) u)
  exact (h.inv₀ (real_inner_self_pos.mpr hu).ne').smul
    (((innerSL ℝ (E := V)).contDiff.smulRight (contDiff_id : ContDiff ℝ ∞ (id : V → V))).continuous.continuousAt)

def transverseScale (τ : ℝ) (p q : V) : ℝ :=
  Real.sqrt (1+(1-τ^2)*‖p‖^2/‖q‖^2)

def flatten (τ : ℝ) (P : V →L[ℝ] V) (v : V) : V :=
  τ • (P v)+transverseScale τ (P v) (v-P v) • (v-P v)

theorem scale_pos (τ : unitInterval) (p q : V) : 0<transverseScale τ p q := by
  have hτ : 0≤1-(τ:ℝ)^2 := by nlinarith [τ.property.1,τ.property.2,mul_nonneg τ.property.1 (sub_nonneg.mpr τ.property.2)]
  exact Real.sqrt_pos.mpr (by positivity)

theorem flatten_one (P : V →L[ℝ] V) (v : V) : flatten 1 P v=v := by
  simp only [flatten,transverseScale,one_pow,sub_self,zero_mul,zero_div,add_zero,Real.sqrt_one,one_smul]
  abel

theorem flatten_fixed (τ : ℝ) (P : V →L[ℝ] V) (v : V) (eq : P v=0) : flatten τ P v=v := by
  simp [flatten,transverseScale,eq]

theorem flatten_projection (τ : ℝ) (P : V →L[ℝ] V) (v : V) (h : P (P v)=P v) :
    P (flatten τ P v)=τ • P v := by
  simp only [flatten,map_add,map_smul,map_sub,h,sub_self,smul_zero,add_zero]

theorem flatten_nonpolar (τ : unitInterval) (P : V →L[ℝ] V) (v : V)
    (hi : P (P v)=P v) (hn : v-P v≠0) : flatten τ P v-P (flatten τ P v)≠0 := by
  rw [flatten_projection _ _ _ hi,flatten]
  have cancel (p q : V) : p+q-p=q := by abel
  rw [cancel]
  exact smul_ne_zero (scale_pos τ _ _).ne' hn

theorem flatten_norm (τ : unitInterval) (P : V →L[ℝ] V) (v : V)
    (ho : inner ℝ (P v) (v-P v)=0) (hn : v-P v≠0) : ‖flatten τ P v‖=‖v‖ := by
  let p := P v
  let q := v-p
  let t : ℝ := τ
  let c := transverseScale t p q
  have hq : ‖q‖^2≠0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hn)
  have nonneg : 0≤1-t^2 := by
    have ht₁ : 0≤t := τ.property.1
    have ht₂ : 0≤1-t := sub_nonneg.mpr τ.property.2
    nlinarith [mul_nonneg ht₁ ht₂]
  have hc : c^2 = 1+(1-t^2)*‖p‖^2/‖q‖^2 := Real.sq_sqrt (by positivity)
  have eq : c^2*‖q‖^2=‖q‖^2+(1-t^2)*‖p‖^2 := by rw [hc,add_mul,one_mul,div_mul_cancel₀ _ hq]
  have norm₀ := norm_add_sq_eq_norm_sq_add_norm_sq_real (x := p) (y := q) ho
  have split : p+q=v := by dsimp [q]; abel
  rw [split] at norm₀
  have orth : inner ℝ (t • p) (c • q)=0 := by rw [real_inner_smul_left,real_inner_smul_right,ho]; ring
  have norm₁ := norm_add_sq_eq_norm_sq_add_norm_sq_real orth
  simp only [← sq] at norm₀ norm₁
  change ‖flatten τ P v‖^2=‖t • p‖^2+‖c • q‖^2 at norm₁
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at norm₁
  nlinarith [norm_nonneg (flatten τ P v),norm_nonneg v,eq,norm₀,norm₁]

theorem flatten_continuousAt (τ : ℝ) (P : V →L[ℝ] V) (v : V) (hn : v-P v≠0) :
    ContinuousAt (fun z : ℝ × (V →L[ℝ] V) × V => flatten z.1 z.2.1 z.2.2) (τ,P,v) := by
  let z : ℝ × (V →L[ℝ] V) × V := (τ,P,v)
  have hP : ContinuousAt (fun w : ℝ × (V →L[ℝ] V) × V => w.2.1) z :=
    ContinuousAt.comp (f := Prod.snd) (g := Prod.fst) (x := z) continuousAt_fst continuousAt_snd
  have hv : ContinuousAt (fun w : ℝ × (V →L[ℝ] V) × V => w.2.2) z :=
    ContinuousAt.comp (f := Prod.snd) (g := Prod.snd) (x := z) continuousAt_snd continuousAt_snd
  have hp : ContinuousAt (fun z : ℝ × (V →L[ℝ] V) × V => z.2.1 z.2.2) z :=
    hP.clm_apply hv
  have hq := hv.sub hp
  have hc : ContinuousAt (fun w : ℝ × (V →L[ℝ] V) × V =>
      transverseScale w.1 (w.2.1 w.2.2) (w.2.2 - w.2.1 w.2.2)) z := by
    unfold transverseScale
    exact (continuousAt_const.add (((continuousAt_const.sub (continuousAt_fst.pow 2)).mul
      (hp.norm.pow 2)).div (hq.norm.pow 2) (pow_ne_zero _ (norm_ne_zero_iff.mpr hn)))).sqrt
  exact (continuousAt_fst.smul hp).add (hc.smul hq)

end Coefficient

section Physical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The rank-one reading which moves a physical normal vector along the
left line by the selected angular column. -/
def physicalAxis (l : E) (r : FourEnergy) : EnergyColumnSpace E →L[ℝ] EnergyColumnSpace E :=
  lineMap (heightRieszColumns l r)

theorem riesz_ne_zero (l : E) (r : FourEnergy) (hl : l≠0) (hr : r≠0) : heightRieszColumns l r≠0 := by
  let B := (innerSL ℝ r).toLinearMap.smulRight l
  have h : inner ℝ l (B r)≠0 := by
    change inner ℝ l (inner ℝ r r • l)≠0
    rw [real_inner_smul_right]
    exact mul_ne_zero (real_inner_self_pos.mpr hr).ne' (real_inner_self_pos.mpr hl).ne'
  intro zero
  apply h
  rw [← inner_heightRieszColumns l r B,zero,inner_zero_left]

theorem riesz_smul (l : E) (r : FourEnergy) (c : ℝ) :
    heightRieszColumns (c • l) r=c • heightRieszColumns l r := by
  apply PiLp.ext
  intro i
  change inner ℝ (EuclideanSpace.basisFun (Fin 4) ℝ i) r • (c • l)=
    c • (inner ℝ (EuclideanSpace.basisFun (Fin 4) ℝ i) r • l)
  rw [smul_comm]

theorem physicalAxis_scale (l : E) (r : FourEnergy) (c : ℝ) (hc : c≠0) (hl : l≠0) (hr : r≠0) :
    physicalAxis (c • l) r=physicalAxis l r := by
  change lineMap (heightRieszColumns (c • l) r)=_
  exact (congrArg lineMap (riesz_smul l r c)).trans (lineMap_scale _ hc _ (riesz_ne_zero l r hl hr))

theorem physical_height_scaled (l : E) (r : FourEnergy) (hl : l≠0) (hr : r≠0) (τ : ℝ) (A : EnergyColumnSpace E) :
    inner ℝ l (energyColumnOperator (flatten τ (physicalAxis l r) A) r)=τ*inner ℝ l (energyColumnOperator A r) := by
  let u := heightRieszColumns l r
  have nz : u≠0 := riesz_ne_zero l r hl hr
  have h (X : EnergyColumnSpace E) : inner ℝ l (energyColumnOperator X r)=inner ℝ u X := by
    let B := energyColumnEquiv.symm X
    have hB : fourEnergyColumns B=X := energyColumnEquiv.apply_symm_apply X
    have eq := inner_heightRieszColumns l r B
    rw [hB] at eq
    exact eq.symm
  rw [h,h]
  have perp : inner ℝ u (A-lineMap u A)=0 := by rw [inner_sub_right,lineMap_preserves_height u A nz,sub_self]
  change inner ℝ u (τ • lineMap u A+transverseScale τ _ _ • (A-lineMap u A))=τ*inner ℝ u A
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,lineMap_preserves_height u A nz,perp,
    mul_zero,add_zero]

theorem energy_sphere_preserved (l : E) (r : FourEnergy) (hl : l≠0) (hr : r≠0)
    (τ : unitInterval) (A : EnergyColumnSpace E) (hn : A-physicalAxis l r A≠0) :
    ‖flatten τ (physicalAxis l r) A‖=‖A‖ :=
  flatten_norm τ _ A (lineMap_orthogonal _ A (riesz_ne_zero l r hl hr)) hn

#print axioms flatten_norm
#print axioms flatten_continuousAt
#print axioms physicalAxis_scale
#print axioms physical_height_scaled

end Physical

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

