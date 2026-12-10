import CriticalEmbedding.Coefficients.NormalProductPatches
import CriticalEmbedding.Coefficients.NativeDiscriminantSlice

/-!
# Relative groups of an original residual-coordinate patch

In an actual parameter chart, take the inverse image of a tangent ball
times a closed normal disk. Every neighborhood of the original center
contains such a patch. Restriction of the same coordinate homeomorphism
gives an isomorphism of pairs when the good parameters are exactly those
with nonzero residual. This computes their integral local groups in all
degrees without replacing the parameter pair by abstract fiber data.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.ResidualHomologyPatch

open CategoryTheory CategoryTheory.Limits Set Function Filter
open FlagStarRows.ClosedIncidence LocalRelativeHomology NormalDisk
open NormalProductPatches NormalHomologyDegrees SingularChainComparison
open scoped Classical Topology

variable {P Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {F : P → Y} {a : P} {O : Set P} (H : ResidualCoordinates F a O)

abbrev Tangent (F : P → Y) (a : P) := (fderiv ℝ F a).ker
abbrev Base (s : ℝ) := Metric.ball (0:Tangent F a) s

def patch (s r : ℝ) : Set P :=
  H.chart.source ∩ H.chart ⁻¹' (Base (F := F) (a := a) s ×ˢ Metric.closedBall (0:Y) r)

theorem patch_nhds {s r : ℝ} (hs : 0<s) (hr : 0<r) : patch H s r∈𝓝 a := by
  have prod : Base (F := F) (a := a) s ×ˢ Metric.closedBall (0:Y) r∈𝓝 ((0:Tangent F a),(0:Y)) :=
    prod_mem_nhds (Metric.ball_mem_nhds _ hs) (Metric.closedBall_mem_nhds _ hr)
  have pre := (H.chart.continuousAt H.center).preimage_mem_nhds (H.at_center.symm ▸ prod)
  exact inter_mem (H.chart.open_source.mem_nhds H.center) pre

theorem cofinal {N : Set P} (nhood : N∈𝓝 a) :
    ∃ s r : ℝ,0<s ∧ 0<r ∧ Base (F := F) (a := a) s ×ˢ Metric.closedBall (0:Y) r⊆H.chart.target ∧
      patch H s r⊆N := by
  have zeroIn : ((0:Tangent F a),(0:Y))∈H.chart.target := H.at_center ▸ H.chart.map_source H.center
  have center : H.chart.symm ((0:Tangent F a),(0:Y))=a := H.at_center ▸ H.chart.left_inv H.center
  have hits : H.chart.symm ⁻¹' N∈𝓝 ((0:Tangent F a),(0:Y)) :=
    (H.chart.symm.continuousAt zeroIn).preimage_mem_nhds (center.symm ▸ nhood)
  obtain ⟨U,hU,V,hV,box⟩ := mem_nhds_prod_iff.mp (inter_mem (H.chart.open_target.mem_nhds zeroIn) hits)
  obtain ⟨s,hs,sU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨R,hR,RV⟩ := Metric.mem_nhds_iff.mp hV
  let r := R/2
  have hr : 0<r := half_pos hR
  have small : Base (F := F) (a := a) s ×ˢ Metric.closedBall (0:Y) r⊆U×ˢV :=
    fun _ x => ⟨sU x.1,RV (Metric.closedBall_subset_ball (by dsimp [r]; linarith) x.2)⟩
  refine ⟨s,r,hs,hr,fun _ x => (box (small x)).1,?_⟩
  intro p hp
  have hh : H.chart.symm (H.chart p)∈N := (box (small hp.2)).2
  simpa only [H.chart.left_inv hp.1] using hh

def productCoordinates (s r : ℝ)
    (box : Base (F := F) (a := a) s ×ˢ Metric.closedBall (0:Y) r⊆H.chart.target) :
    patch H s r ≃ₜ Base (F := F) (a := a) s × Disk Y r where
  toFun p := (⟨(H.chart p.val).1,p.property.2.1⟩,⟨(H.chart p.val).2,p.property.2.2⟩)
  invFun q := ⟨H.chart.symm (q.1.val,q.2.val),by
    have hit := box (show (q.1.val,q.2.val)∈Base (F := F) (a := a) s ×ˢ Metric.closedBall (0:Y) r from ⟨q.1.property,q.2.property⟩)
    exact ⟨H.chart.map_target hit,by rw [Set.mem_preimage,H.chart.right_inv hit]; exact ⟨q.1.property,q.2.property⟩⟩⟩
  left_inv p := Subtype.ext (H.chart.left_inv p.property.1)
  right_inv q := by
    have hit := box (show (q.1.val,q.2.val)∈Base (F := F) (a := a) s ×ˢ Metric.closedBall (0:Y) r from ⟨q.1.property,q.2.property⟩)
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst (H.chart.right_inv hit))
    · exact Subtype.ext (congrArg Prod.snd (H.chart.right_inv hit))
  continuous_toFun := by
    have hh : Continuous (fun p : patch H s r => H.chart p.val) :=
      H.chart.continuousOn.comp_continuous continuous_subtype_val (fun p => p.property.1)
    exact ((continuous_fst.comp hh).subtype_mk _).prodMk ((continuous_snd.comp hh).subtype_mk _)
  continuous_invFun := by
    have hh : Continuous (fun q : Base (F := F) (a := a) s × Disk Y r => (q.1.val,q.2.val)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
    exact (H.chart.symm.continuousOn.comp_continuous hh (fun p => box ⟨p.1.property,p.2.property⟩)).subtype_mk _

def originalPair (G : Set P) (s r : ℝ) : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of (patch H s r)) {p | p.val∈G}

/-- A homeomorphism of the original spaces preserving both subspaces
gives the indicated genuine map of pairs in each direction. -/
def subsetEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (A : Set X) (B : Set Y) (ok : ∀ x,x∈A ↔ e x∈B) :
    TopPair.ofSubset (X := TopCat.of X) A ≅ TopPair.ofSubset (X := TopCat.of Y) B where
  hom := TopPair.ofHom (TopCat.ofHom ⟨e,e.continuous⟩) (TopCat.ofHom
    ⟨fun x => ⟨e x.val,(ok x.val).mp x.property⟩,(e.continuous.comp continuous_subtype_val).subtype_mk _⟩) rfl
  inv := TopPair.ofHom (TopCat.ofHom ⟨e.symm,e.symm.continuous⟩) (TopCat.ofHom
    ⟨fun y => ⟨e.symm y.val,(ok _).mpr ((e.apply_symm_apply y.val).symm ▸ y.property)⟩,
      (e.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩) rfl
  hom_inv_id := by
    apply MorphismProperty.Arrow.Hom.ext
    · exact TopCat.ext (fun x => Subtype.ext (e.symm_apply_apply x.val))
    · exact TopCat.ext e.symm_apply_apply
  inv_hom_id := by
    apply MorphismProperty.Arrow.Hom.ext
    · exact TopCat.ext (fun x => Subtype.ext (e.apply_symm_apply x.val))
    · exact TopCat.ext e.apply_symm_apply

def patchEquiv (G : Set P) (good : ∀ p∈H.chart.source,p∈G ↔ (H.chart p).2≠0) (s r : ℝ)
    (box : Base (F := F) (a := a) s ×ˢ Metric.closedBall (0:Y) r⊆H.chart.target) :
    originalPair H G s r ≅ tube (TopCat.of (Base (F := F) (a := a) s)) (X := TopCat.of (Disk Y r)) {v | (v:Y)≠0} :=
  subsetEquiv (productCoordinates H s r box) _ _ (fun p => good p.val p.property.1)

def originalDiskIso (G : Set P) (good : ∀ p∈H.chart.source,p∈G ↔ (H.chart p).2≠0) (s r : ℝ) (hs : 0<s)
    (box : Base (F := F) (a := a) s ×ˢ Metric.closedBall (0:Y) r⊆H.chart.target) (k : ℕ) :
    (integral k).obj (originalPair H G s r) ≅ (integral k).obj (diskPair Y r) :=
  (integral k).mapIso (patchEquiv H G good s r box) ≪≫ convexTubeIso _ (Base (F := F) (a := a) s)
    (convex_ball _ _) (⟨0,Metric.mem_ball_self hs⟩ : Base (F := F) (a := a) s) IntObject k

theorem original_groups (G : Set P) (good : ∀ p∈H.chart.source,p∈G ↔ (H.chart p).2≠0)
    (c : ℕ) (hc : 0<c) (dim : Module.finrank ℝ Y=c) (N : Set P) (hN : N∈𝓝 a) :
    ∃ s r : ℝ,0<s ∧ 0<r ∧ patch H s r⊆N ∧ patch H s r∈𝓝 a ∧
      Nonempty ((integral c).obj (originalPair H G s r) ≃+ IncidenceOrientation.OrientationLattice (Fin c) Y) ∧
      ∀ k : ℕ,k≠c → IsZero ((integral k).obj (originalPair H G s r)) := by
  obtain ⟨s,r,hs,hr,box,small⟩ := cofinal H hN
  obtain ⟨⟨orientation⟩,off⟩ := disk_groups Y c hc dim r hr
  refine ⟨s,r,hs,hr,small,patch_nhds H hs hr,⟨(NormalOrientationClass.underlyingGroup
    (originalDiskIso H G good s r hs box c)).trans orientation⟩,?_⟩
  exact fun k hk => IsZero.of_iso (off k hk) (originalDiskIso H G good s r hs box k)

/-- Read the same original defining residual on every patch. -/
def read (G : Set P) (good : ∀ p∈H.chart.source,p∈G ↔ (H.chart p).2≠0) (s r : ℝ) :
    originalPair H G s r ⟶ normalPair Y := by
  let f : C(patch H s r,Y) :=
    ⟨fun p => (H.chart p.val).2,continuous_snd.comp (H.chart.continuousOn.comp_continuous continuous_subtype_val
      (fun p : patch H s r => p.property.1))⟩
  exact TopPair.ofHom (TopCat.ofHom f) (TopCat.ofHom
    ⟨fun p => ⟨f p.val,(good _ p.val.property.1).mp p.property⟩,(f.continuous.comp continuous_subtype_val).subtype_mk _⟩) rfl

theorem read_original (G : Set P) (good : ∀ p∈H.chart.source,p∈G ↔ (H.chart p).2≠0)
    (s r : ℝ) (p : patch H s r) : TopPair.Hom.fst (read H G good s r) p=F p.val := H.normal_coordinate _

def fullIso (G : Set P) (good : ∀ p∈H.chart.source,p∈G ↔ (H.chart p).2≠0) (s r : ℝ) (hs : 0<s) (hr : 0<r)
    (box : Base (F := F) (a := a) s ×ˢ Metric.closedBall (0:Y) r⊆H.chart.target) (k : ℕ) :
    (integral k).obj (originalPair H G s r) ≅ (integral k).obj (normalPair Y) :=
  originalDiskIso H G good s r hs box k ≪≫ diskInclusionIso Y r hr IntObject k

private theorem composed_read (Q : TopPair.{0} ⥤ ModuleCat.{0} ℤ)
    {X₀ X₁ X₂ X₃ : TopPair.{0}} (e : X₀ ≅ X₁) (v : X₁ ⟶ X₂) (w : X₂ ⟶ X₃)
    (u : X₀ ⟶ X₃) (j : Q.obj X₁ ≅ Q.obj X₂) (l : Q.obj X₂ ≅ Q.obj X₃)
    (hv : j.hom=Q.map v) (hw : l.hom=Q.map w) (he : (e.hom ≫ v) ≫ w=u) :
    ((Q.mapIso e ≪≫ j) ≪≫ l).hom=Q.map u := by
  change (Q.map e.hom ≫ j.hom) ≫ l.hom=Q.map u
  rw [hv,hw,← Q.map_comp,← Q.map_comp,he]

private theorem convex_projection_hom {X : TopCat.{0}} (U : Set X)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Z : Set W) (hZ : Convex ℝ Z) (b : Z) (k : ℕ) :
    (convexTubeIso U Z hZ b IntObject k).hom=(integral k).map (projection (TopCat.of Z) U) := rfl

private theorem disk_inclusion_hom (r : ℝ) (hr : 0<r) (k : ℕ) :
    (diskInclusionIso Y r hr IntObject k).hom=(integral k).map (diskInclusion Y r) := rfl

set_option maxHeartbeats 600000 in
theorem fullIso_hom (G : Set P) (good : ∀ p∈H.chart.source,p∈G ↔ (H.chart p).2≠0) (s r : ℝ) (hs : 0<s) (hr : 0<r)
    (box : Base (F := F) (a := a) s ×ˢ Metric.closedBall (0:Y) r⊆H.chart.target) (k : ℕ) :
    (fullIso H G good s r hs hr box k).hom=(integral k).map (read H G good s r) := by
  let U : Set (TopCat.of (Disk Y r)) := {v | (v:Y)≠0}
  let B := TopCat.of (Base (F := F) (a := a) s)
  let Z := Base (F := F) (a := a) s
  let b : Z := ⟨0,Metric.mem_ball_self hs⟩
  have readEq : ((patchEquiv H G good s r box).hom ≫ projection (X := TopCat.of (Disk Y r)) B U) ≫ diskInclusion Y r =
      read H G good s r := by
    apply MorphismProperty.Arrow.Hom.ext <;> apply TopCat.ext <;> intro x <;> rfl
  exact composed_read (integral k) (patchEquiv H G good s r box) (projection (X := TopCat.of (Disk Y r)) B U)
    (diskInclusion Y r) (read H G good s r)
    (convexTubeIso (X := TopCat.of (Disk Y r)) U Z (convex_ball _ _) b IntObject k) (diskInclusionIso Y r hr IntObject k)
    (convex_projection_hom (X := TopCat.of (Disk Y r)) U Z (convex_ball _ _) b k) (disk_inclusion_hom (Y := Y) r hr k) readEq

def inclusion (G : Set P) {s r t u : ℝ} (small : patch H s r⊆patch H t u) :
    originalPair H G s r ⟶ originalPair H G t u :=
  TopPair.ofHom (TopCat.ofHom ⟨Set.inclusion small,continuous_subtype_val.subtype_mk _⟩)
    (TopCat.ofHom ⟨fun x => ⟨Set.inclusion small x.val,x.property⟩,
      ((continuous_subtype_val.subtype_mk _).comp continuous_subtype_val).subtype_mk _⟩) rfl

theorem inclusion_read (G : Set P) (good : ∀ p∈H.chart.source,p∈G ↔ (H.chart p).2≠0)
    {s r t u : ℝ} (small : patch H s r⊆patch H t u) :
    inclusion H G small ≫ read H G good t u=read H G good s r := by
  apply MorphismProperty.Arrow.Hom.ext <;> apply TopCat.ext <;> intro x <;> rfl

/-- Shrinking either patch radius induces the identity once both groups
are read by the original residual, not just an isomorphism with unknown sign. -/
theorem restriction (G : Set P) (good : ∀ p∈H.chart.source,p∈G ↔ (H.chart p).2≠0)
    {s r t u : ℝ} (hs : 0<s) (hr : 0<r) (ht : 0<t) (hu : 0<u)
    (box : Base (F := F) (a := a) s ×ˢ Metric.closedBall (0:Y) r⊆H.chart.target)
    (box' : Base (F := F) (a := a) t ×ˢ Metric.closedBall (0:Y) u⊆H.chart.target) (small : patch H s r⊆patch H t u) (k : ℕ) :
    (integral k).map (inclusion H G small) ≫ (fullIso H G good t u ht hu box' k).hom=(fullIso H G good s r hs hr box k).hom := by
  rw [fullIso_hom,fullIso_hom,← (integral k).map_comp,inclusion_read]

theorem restriction_isIso (G : Set P) (good : ∀ p∈H.chart.source,p∈G ↔ (H.chart p).2≠0)
    {s r t u : ℝ} (hs : 0<s) (hr : 0<r) (ht : 0<t) (hu : 0<u)
    (box : Base (F := F) (a := a) s ×ˢ Metric.closedBall (0:Y) r⊆H.chart.target)
    (box' : Base (F := F) (a := a) t ×ˢ Metric.closedBall (0:Y) u⊆H.chart.target) (small : patch H s r⊆patch H t u) (k : ℕ) :
    IsIso ((integral k).map (inclusion H G small)) := by
  let i := fullIso H G good s r hs hr box k
  let j := fullIso H G good t u ht hu box' k
  have eq : (integral k).map (inclusion H G small)=i.hom ≫ j.inv := by
    apply (cancel_mono j.hom).mp
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
    exact restriction H G good hs hr ht hu box box' small k
  rw [eq]
  infer_instance

#print axioms read_original
#print axioms fullIso_hom
#print axioms restriction_isIso

#print axioms cofinal
#print axioms productCoordinates
#print axioms originalDiskIso
#print axioms original_groups

end CriticalEmbedding.Coefficients.ResidualHomologyPatch
