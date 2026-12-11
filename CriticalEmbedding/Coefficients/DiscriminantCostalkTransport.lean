import CriticalEmbedding.Coefficients.CostalkMapGerms
import CriticalEmbedding.Coefficients.DiscriminantOrientationCostalk

/-!
# Local transport along the original discriminant

In a residual product chart, translate the horizontal coordinate
from one point of the zero locus to another. Restrict to the genuine
overlap with the translated chart target. This gives inverse germs
of pairs in the original parameter space, preserving every normal
coordinate and hence the original good subspace. Their induced maps
of integral local classes compose on triples of points in the patch.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.DiscriminantCostalkTransport

open CategoryTheory Set Function Filter
open NormalHomologyCostalk CostalkMapGerms ResidualHomologyPatch
open LocalRelativeHomology FlagStarRows.ClosedIncidence
open scoped Classical Topology

variable {P Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {F : P → Y} {a : P} {O : Set P} (H : ResidualCoordinates F a O)
  (G : Set P) (good : ∀ p∈H.chart.source,p∈G ↔ (H.chart p).2≠0)

def Locus := {p : P // p∈H.chart.source ∧ (H.chart p).2=0}

def center : Locus H :=
  ⟨a,H.center,congrArg Prod.snd H.at_center⟩

def translated (p q : Locus H) (v : Tangent F a × Y) : Tangent F a × Y :=
  (v.1+(H.chart q.val).1-(H.chart p.val).1,v.2)

theorem translation_continuous (p q : Locus H) : Continuous (translated H p q) :=
  ((continuous_fst.add continuous_const).sub continuous_const).prodMk continuous_snd

theorem translation_center (p q : Locus H) : translated H p q (H.chart p.val)=H.chart q.val := by
  apply Prod.ext
  · change (H.chart p.val).1+(H.chart q.val).1-(H.chart p.val).1=(H.chart q.val).1
    abel
  · exact p.property.2.trans q.property.2.symm

theorem translation_self (p : Locus H) (v : Tangent F a × Y) : translated H p p v=v := by
  apply Prod.ext
  · change v.1+(H.chart p.val).1-(H.chart p.val).1=v.1
    abel
  · rfl

theorem translation_comp (p q r : Locus H) (v : Tangent F a × Y) :
    translated H q r (translated H p q v)=translated H p r v := by
  apply Prod.ext
  · change (v.1+(H.chart q.val).1-(H.chart p.val).1)+(H.chart r.val).1-(H.chart q.val).1=
      v.1+(H.chart r.val).1-(H.chart p.val).1
    abel
  · rfl

def shift (p q : Locus H) (v : P) : P := H.chart.symm (translated H p q (H.chart v))

def domain (p q : Locus H) : Set P :=
  H.chart.source ∩ (fun v => translated H p q (H.chart v)) ⁻¹' H.chart.target

theorem domain_near (p q : Locus H) : domain H p q∈𝓝 p.val := by
  have ht : ContinuousAt (fun v => translated H p q (H.chart v)) p.val :=
    (translation_continuous H p q).continuousAt.comp (H.chart.continuousAt p.property.1)
  have hit : H.chart.target∈𝓝 (translated H p q (H.chart p.val)) := by
    rw [translation_center]
    exact H.chart.open_target.mem_nhds (H.chart.map_source q.property.1)
  exact inter_mem (H.chart.open_source.mem_nhds p.property.1) (ht.preimage_mem_nhds hit)

theorem shift_in (p q : Locus H) {v : P} (hv : v∈domain H p q) : shift H p q v∈H.chart.source :=
  H.chart.map_target hv.2

theorem shift_coordinates (p q : Locus H) {v : P} (hv : v∈domain H p q) :
    H.chart (shift H p q v)=translated H p q (H.chart v) := H.chart.right_inv hv.2

theorem shift_normal (p q : Locus H) {v : P} (hv : v∈domain H p q) : F (shift H p q v)=F v := by
  calc
    _=(H.chart (shift H p q v)).2 := (H.normal_coordinate _).symm
    _=(translated H p q (H.chart v)).2 := congrArg Prod.snd (shift_coordinates H p q hv)
    _=(H.chart v).2 := rfl
    _=F v := H.normal_coordinate v

include good in
theorem shift_good (p q : Locus H) {v : P} (hv : v∈domain H p q) : shift H p q v∈G ↔ v∈G := by
  rw [good _ (shift_in H p q hv),good _ hv.1,shift_coordinates H p q hv] <;> rfl

def shiftGerm (p q : Locus H) : Germ G G p.val q.val where
  f := shift H p q
  domain := domain H p q
  near := domain_near H p q
  continuousOn := H.chart.symm.continuousOn.comp
    ((translation_continuous H p q).comp_continuousOn (H.chart.continuousOn.mono inter_subset_left)) (fun _ h => h.2)
  center := by rw [shift,translation_center,H.chart.left_inv q.property.1]
  preserves := fun _ hv h => (shift_good H G good p q hv).mpr h

theorem shift_identity (p : Locus H) : shift H p p =ᶠ[𝓝 p.val] id := by
  filter_upwards [H.chart.open_source.mem_nhds p.property.1] with v hv
  rw [shift,translation_self,H.chart.left_inv hv] <;> rfl

theorem shift_composes (p q r : Locus H) : shift H q r ∘ shift H p q =ᶠ[𝓝 p.val] shift H p r := by
  filter_upwards [domain_near H p q] with v hv
  change H.chart.symm (translated H q r (H.chart (shift H p q v)))=H.chart.symm (translated H p r (H.chart v))
  rw [shift_coordinates H p q hv,translation_comp]

/-- The original pair germ is invertible; its inverse is the opposite
horizontal translation in the same chart. -/
def transport (p q : Locus H) (k : ℕ) : costalk G p.val k ≃+ costalk G q.val k :=
  germIso (shiftGerm H G good p q) (shiftGerm H G good q p)
    ((shift_composes H p q p).trans (shift_identity H p)) ((shift_composes H q p q).trans (shift_identity H q)) k

theorem transport_self (p : Locus H) (k : ℕ) (x : costalk G p.val k) : transport H G good p p k x=x :=
  ((shiftGerm H G good p p).equal_on (Germ.ident G p.val) (shift_identity H p) k x).trans (Germ.push_id _ _ _ _)

theorem transport_comp (p q r : Locus H) (k : ℕ) (x : costalk G p.val k) :
    transport H G good q r k (transport H G good p q k x)=transport H G good p r k x := by
  let f := shiftGerm H G good p q
  let g := shiftGerm H G good q r
  exact (f.push_trans g k x).symm.trans ((f.trans g).equal_on (shiftGerm H G good p r) (shift_composes H p q r) k x)

/-- A single residual group trivializes all the actual costalks of
the discriminant patch. Horizontal transport is the identity in this
trivialization. -/
def trivialization (p : Locus H) (k : ℕ) : costalk G p.val k ≃+ (integral k).obj (normalPair Y) :=
  (transport H G good p (center H) k).trans (costalkIso H G good k)

theorem trivialization_transports (p q : Locus H) (k : ℕ) (x : costalk G p.val k) :
    trivialization H G good q k (transport H G good p q k x)=trivialization H G good p k x :=
  congrArg (costalkIso H G good k) (transport_comp H G good p q (center H) k x)

def orientation (c : ℕ) (pos : 0<c) (dim : Module.finrank ℝ Y=c) (p : Locus H) :
    costalk G p.val c ≃+ IncidenceOrientation.OrientationLattice (Fin c) Y :=
  (transport H G good p (center H) c).trans (orientationIso H G good c pos dim)

theorem orientation_transports (c : ℕ) (pos : 0<c) (dim : Module.finrank ℝ Y=c) (p q : Locus H)
    (x : costalk G p.val c) :
    orientation H G good c pos dim q (transport H G good p q c x)=orientation H G good c pos dim p x :=
  congrArg (orientationIso H G good c pos dim) (transport_comp H G good p q (center H) c x)

#print axioms shift_normal
#print axioms transport_comp
#print axioms trivialization_transports
#print axioms orientation_transports

end CriticalEmbedding.Coefficients.DiscriminantCostalkTransport
