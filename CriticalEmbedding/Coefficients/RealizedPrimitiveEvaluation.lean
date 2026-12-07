import CriticalEmbedding.Coefficients.RealizedRoomReadings
import CriticalEmbedding.Coefficients.IntegralOrientationCover

/-! Evaluation of every integral primitive on the entire realized
rectangle containing its zero. The inverse coordinate germ admits
an actual inverse on the original good pair, so evaluation itself is
an additive equivalence. -/

noncomputable section
set_option autoImplicit false
namespace CriticalEmbedding.Coefficients.RealizedPrimitiveEvaluation
open Set Function Filter CategoryTheory
open FlagStarRows.ClosedIncidence NormalHomologyCostalk NormalSlicePatches
  ResidualHomologyPatch CostalkMapGerms RealizedRoomReadings
open scoped Classical Topology

variable {P Y B : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [TopologicalSpace B]
  {F : P → Y} {a : P} {O : Set P} (H : ResidualCoordinates F a O)
  (U : Set P) (good : ∀ p∈H.chart.source,p∈U ↔ (H.chart p).2≠0)
  (e : OpenPartialHomeomorph P B) (W : Set B) (G : Set W) (i : RadiusPair H)
local notation "A" => (neighborhood H i).val
local notation "V" => realized e W A
variable (src : A⊆e.source) (kept : MapsTo e A W)
  (matches : ∀ p∈A,∀ h : e p∈W,((⟨e p,h⟩ : W)∈G ↔ p∈U))
  (q : W) (hq : q∈V) (bad : q∉G)
local notation "g" => inward H U good e W G i kept matches q hq bad
local notation "p₀" => e.symm q.val
local notation "here" => near_coordinates H U good e W G i kept matches q hq bad

private def out (p : P) : W := if h : e p∈W then ⟨e p,h⟩ else q

private theorem out_val (p : P) (h : p∈A) : (out e W q p).val=e p := by
  simp only [out,dif_pos (kept h)]

local notation "back" => out e W q

def outward : Germ U G p₀ q where
  f := back
  domain := A
  near := here
  continuousOn := by
    apply continuousOn_iff_continuous_restrict.mpr
    let v : A → W := fun x => ⟨e x.val,kept x.property⟩
    have co : Continuous v := (e.continuousOn.comp_continuous continuous_subtype_val
      (fun x => src x.property)).subtype_mk _
    exact co.congr fun x => Subtype.ext (out_val H e W i kept q x.val x.property).symm
  center := Subtype.ext ((out_val H e W i kept q p₀ hq.2).trans (e.right_inv hq.1))
  preserves := by
    intro p hp h
    have eq : back p=⟨e p,kept hp⟩ := Subtype.ext (out_val H e W i kept q p hp)
    exact eq.symm ▸ (matches p hp (kept hp)).mpr h

local notation "j" => outward H U good e W G i src kept matches q hq bad

theorem inward_isBijective (k : ℕ) : Bijective (g.push k) := by
  have l : j.f ∘ g.f =ᶠ[𝓝 q] id := by
    filter_upwards [g.near] with w hw
    change back (e.symm w.val)=w
    exact Subtype.ext ((out_val H e W i kept q _ hw.2).trans (e.right_inv hw.1))
  have r : g.f ∘ j.f =ᶠ[𝓝 p₀] id := by
    filter_upwards [here] with p hp
    change e.symm (back p).val=p
    rw [out_val H e W i kept q p hp,e.left_inv (src hp)]
  exact (germIso g j l r k).bijective

/-- The forward map is evaluation of the original neighborhood family. -/
def evaluation (k : ℕ) : costalk G q k ≃+ localGroup G V k :=
  evaluationIso H U good e W G i src kept matches q hq bad k
    (inward_isBijective H U good e W G i src kept matches q hq bad k)

theorem evaluation_read (k : ℕ) (x : costalk G q k) :
    evaluation H U good e W G i src kept matches q hq bad k x=x.val
      ⟨V,near_rectangle H U good e W G i kept matches q hq bad⟩ :=
  evaluationIso_apply H U good e W G i src kept matches q hq bad k
    (inward_isBijective H U good e W G i src kept matches q hq bad k) x

/-- An additive equivalence carries an actual integral generator to
a generator. The chosen numerical read may change its sign. -/
def image {L K : Type*} [AddCommGroup L] [AddCommGroup K] (f : L ≃+ K)
    (t : IntegralOrientationCover.Primitive L) : IntegralOrientationCover.Primitive K := by
  refine ⟨f t.val,?_⟩
  obtain ⟨e,positive⟩ := t.property
  exact ⟨f.symm.trans e,by change e (f.symm (f t.val))=1; rw [f.symm_apply_apply,positive]⟩

def onRoom (k : ℕ) (x : IntegralOrientationCover.Primitive (costalk G q k)) :
    IntegralOrientationCover.Primitive (localGroup G V k) :=
  image (evaluation H U good e W G i src kept matches q hq bad k) x

theorem onRoom_read (k : ℕ) (x : IntegralOrientationCover.Primitive (costalk G q k)) :
    (onRoom H U good e W G i src kept matches q hq bad k x).val=x.val.val
      ⟨V,near_rectangle H U good e W G i kept matches q hq bad⟩ :=
  evaluation_read H U good e W G i src kept matches q hq bad k x.val

#print axioms inward_isBijective
#print axioms evaluation_read
#print axioms onRoom_read
end CriticalEmbedding.Coefficients.RealizedPrimitiveEvaluation
