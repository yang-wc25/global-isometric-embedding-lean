import CriticalEmbedding.Coefficients.ResidualSliceCostalk

/-! Cofinal open product neighborhoods and their maps under a transverse
slice. All maps on relative homology are induced by the original maps of
pairs on these neighborhoods. -/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.NormalSlicePatches

open CategoryTheory Set Function Filter
open LocalRelativeHomology SingularChainComparison NormalProductPatches NormalDisk
open FlagStarRows.ClosedIncidence ResidualHomologyPatch NormalHomologyCostalk CostalkMapGerms
open scoped Classical Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev OpenDisk (E : Type) [NormedAddCommGroup E] (r : ℝ) := Metric.ball (0:E) r
abbrev OpenPuncture (E : Type) [NormedAddCommGroup E] (r : ℝ) :=
  {v : OpenDisk E r // (v:E)≠0}

def openDiskPair (E : Type) [NormedAddCommGroup E] (r : ℝ) : TopPair :=
  TopPair.ofSubset (X := TopCat.of (OpenDisk E r)) {v | (v:E)≠0}

def openDiskInclusion (r : ℝ) : openDiskPair E r ⟶ normalPair E :=
  TopPair.ofHom (TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)
    (TopCat.ofHom ⟨fun x => ⟨x.val.val,x.property⟩,(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩) rfl

def innerDisk (r t : ℝ) (inside : t<r) : diskPair E t ⟶ openDiskPair E r := by
  let f : C(Disk E t, OpenDisk E r) :=
    ⟨fun x => ⟨x.val,Metric.closedBall_subset_ball inside x.property⟩,continuous_subtype_val.subtype_mk _⟩
  exact TopPair.ofHom (TopCat.ofHom f) (TopCat.ofHom
    ⟨fun x => ⟨f x.val,x.property⟩,(f.continuous.comp continuous_subtype_val).subtype_mk _⟩) rfl

private theorem clamp_stays {r t : ℝ} (inside : t<r) (pos : 0<t) (u : unitInterval) (v : OpenDisk E r) :
    clampHomotopy t u v.val∈Metric.ball (0:E) r := by
  have hc := Metric.closedBall_subset_ball inside (clamp_disk pos v.val)
  have h := (convex_ball (0:E) r) hc v.property (sub_nonneg.mpr u.property.2) u.property.1
    (show 1-(u:ℝ)+(u:ℝ)=1 by ring)
  simpa only [clampHomotopy,clamp,add_smul,mul_smul] using h

private def openClampSlide {r t : ℝ} (inside : t<r) (pos : 0<t) :
    TopPair.Homotopy ((openDiskInclusion (E := E) r ≫ diskRetraction E t pos) ≫ innerDisk r t inside)
      (𝟙 (openDiskPair E r)) where
  fst := {
    toFun p := ⟨clampHomotopy t p.1 p.2.val,clamp_stays inside pos p.1 p.2⟩
    continuous_toFun := ((clampHomotopy_continuous (E := E) t pos).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    map_zero_left v := Subtype.ext (clampHomotopy_zero t v.val)
    map_one_left v := Subtype.ext (clampHomotopy_one t v.val) }
  snd := {
    toFun p := ⟨⟨clampHomotopy t p.1 p.2.val.val,clamp_stays inside pos p.1 p.2.val⟩,
      clampHomotopy_nonzero pos p.1 p.2.property⟩
    continuous_toFun := (((clampHomotopy_continuous (E := E) t pos).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))).subtype_mk _).subtype_mk _
    map_zero_left v := Subtype.ext (Subtype.ext (clampHomotopy_zero t v.val.val))
    map_one_left v := Subtype.ext (Subtype.ext (clampHomotopy_one t v.val.val)) }
  w := by apply TopCat.ext; intro p; rfl

/-- Integral homology of the open, punctured normal ball, read by its
original inclusion into the full normal pair. -/
theorem openDiskInclusion_isIso (r : ℝ) (hr : 0<r) (k : ℕ) : IsIso ((integral k).map (openDiskInclusion (E := E) r)) := by
  let t := r/2
  have pos : 0<t := half_pos hr
  have ht : t<r := half_lt_self hr
  let j := innerDisk (E := E) r t ht
  let f := openDiskInclusion (E := E) r
  let p := f ≫ diskRetraction E t pos
  have factor : j ≫ f=diskInclusion E t := by apply MorphismProperty.Arrow.Hom.ext <;> rfl
  have left : j ≫ p=𝟙 (diskPair E t) := by
    change j ≫ f ≫ diskRetraction E t pos=_
    rw [← Category.assoc,factor,disk_roundtrip]
  let S := pairIso p j left (openClampSlide ht pos) IntObject k
  let T := diskInclusionIso E t pos IntObject k
  have inv : S.inv=(integral k).map j := pairIso_inv p j left (openClampSlide ht pos) IntObject k
  have eq : (integral k).map f=(S ≪≫ T).hom := by
    apply (cancel_epi S.inv).mp
    rw [Iso.trans_hom,Iso.inv_hom_id_assoc,inv,← (integral k).map_comp,factor] <;> rfl
  rw [eq]
  infer_instance

section Coordinates

variable {P Q Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {F : P → Y} {K : Q → Y} {a : P} {b : Q} {O : Set P} {V : Set Q}
  (A : ResidualCoordinates F a O) (B : ResidualCoordinates K b V)
  {G : Set P} {H : Set Q}
  (ga : ∀ p∈A.chart.source,p∈G ↔ (A.chart p).2≠0)
  (hb : ∀ q∈B.chart.source,q∈H ↔ (B.chart q).2≠0)

def openPatch (i : RadiusPair A) : Set P :=
  A.chart.source ∩ A.chart ⁻¹' (Base (F := F) (a := a) i.s ×ˢ Metric.ball (0:Y) i.r)

theorem openPatch_open (i : RadiusPair A) : IsOpen (openPatch A i) :=
  A.chart.continuousOn.isOpen_inter_preimage A.chart.open_source (Metric.isOpen_ball.prod Metric.isOpen_ball)

theorem openPatch_center (i : RadiusPair A) : a∈openPatch A i :=
  ⟨A.center,by
    rw [mem_preimage,A.at_center]
    exact ⟨Metric.mem_ball_self i.hs,Metric.mem_ball_self i.hr⟩⟩

theorem openPatch_subset (i : RadiusPair A) : openPatch A i ⊆ (neighborhood A i).val :=
  fun _ h => ⟨h.1,h.2.1,Metric.ball_subset_closedBall h.2.2⟩

def openCoordinates (i : RadiusPair A) :
    openPatch A i ≃ₜ Base (F := F) (a := a) i.s × OpenDisk Y i.r where
  toFun p := (⟨(A.chart p.val).1,p.property.2.1⟩,⟨(A.chart p.val).2,p.property.2.2⟩)
  invFun q := ⟨A.chart.symm (q.1.val,q.2.val),by
    have hit := i.box (show (q.1.val,q.2.val)∈Base (F := F) (a := a) i.s ×ˢ Metric.closedBall (0:Y) i.r from
      ⟨q.1.property,Metric.ball_subset_closedBall q.2.property⟩)
    exact ⟨A.chart.map_target hit,by rw [mem_preimage,A.chart.right_inv hit]; exact ⟨q.1.property,q.2.property⟩⟩⟩
  left_inv p := Subtype.ext (A.chart.left_inv p.property.1)
  right_inv q := by
    have hit := i.box (show (q.1.val,q.2.val)∈Base (F := F) (a := a) i.s ×ˢ Metric.closedBall (0:Y) i.r from
      ⟨q.1.property,Metric.ball_subset_closedBall q.2.property⟩)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst (A.chart.right_inv hit)))
      (Subtype.ext (congrArg Prod.snd (A.chart.right_inv hit)))
  continuous_toFun := by
    have ct : Continuous (fun p : openPatch A i => A.chart p.val) :=
      A.chart.continuousOn.comp_continuous continuous_subtype_val (fun p => p.property.1)
    exact ((continuous_fst.comp ct).subtype_mk _).prodMk ((continuous_snd.comp ct).subtype_mk _)
  continuous_invFun := by
    have ct : Continuous (fun p : Base (F := F) (a := a) i.s × OpenDisk Y i.r => (p.1.val,p.2.val)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
    exact (A.chart.symm.continuousOn.comp_continuous ct (fun p => i.box
      ⟨p.1.property,Metric.ball_subset_closedBall p.2.property⟩)).subtype_mk _

def openRead (i : RadiusPair A) : neighborhoodPair G (openPatch A i) ⟶ normalPair Y := by
  let X := TopCat.of (Base (F := F) (a := a) i.s)
  let N : Set (OpenDisk Y i.r) := {y | (y:Y)≠0}
  let e := subsetEquiv (openCoordinates A i) {p : openPatch A i | p.val∈G}
    {p : X × OpenDisk Y i.r | p.2∈N} (fun p => ga p.val p.property.1)
  exact e.hom ≫ projection (X := TopCat.of (OpenDisk Y i.r)) X N ≫ openDiskInclusion i.r

private theorem isIso_mapped_composite (k : ℕ) {X₀ X₁ X₂ X₃ : TopPair.{0}}
    (e : X₀ ≅ X₁) (p : X₁ ⟶ X₂) (j : X₂ ⟶ X₃)
    (hp : IsIso ((integral k).map p)) (hj : IsIso ((integral k).map j)) :
    IsIso ((integral k).map (e.hom ≫ p ≫ j)) := by
  letI := hp
  letI := hj
  rw [(integral k).map_comp,(integral k).map_comp]
  infer_instance

theorem openRead_isIso (i : RadiusPair A) (k : ℕ) : IsIso ((integral k).map (openRead A ga i)) := by
  let X := TopCat.of (Base (F := F) (a := a) i.s)
  let N : Set (OpenDisk Y i.r) := {y | (y:Y)≠0}
  let e := subsetEquiv (openCoordinates A i) {p : openPatch A i | p.val∈G}
    {p : X × OpenDisk Y i.r | p.2∈N} (fun p => ga p.val p.property.1)
  let j := convexTubeIso (X := TopCat.of (OpenDisk Y i.r)) N (Base (F := F) (a := a) i.s) (convex_ball _ _) (⟨0,Metric.mem_ball_self i.hs⟩ : X) IntObject k
  exact isIso_mapped_composite k e (projection (X := TopCat.of (OpenDisk Y i.r)) X N)
    (openDiskInclusion (E := Y) i.r) (show IsIso j.hom from inferInstance)
    (openDiskInclusion_isIso (E := Y) i.r i.hr k)

theorem openRead_original (i : RadiusPair A) (p : openPatch A i) :
    TopPair.Hom.fst (openRead A ga i) p=F p.val := A.normal_coordinate _

variable (f : Germ G H a b)

theorem open_patch_square (i : RadiusPair A) (j : RadiusPair B)
    (inside : openPatch A i ⊆ f.domain) (hit : MapsTo f.f (openPatch A i) (openPatch B j))
    (same : ∀ p∈openPatch A i,K (f.f p)=F p) :
    f.pairMap inside hit ≫ openRead B hb j = openRead A ga i := by
  have eq (p : P) (hp : p∈openPatch A i) : (B.chart (f.f p)).2=(A.chart p).2 :=
    (B.normal_coordinate _).trans ((same p hp).trans (A.normal_coordinate _).symm)
  apply MorphismProperty.Arrow.Hom.ext
  · apply TopCat.ext
    intro p
    exact Subtype.ext (eq p.val.val p.val.property)
  · apply TopCat.ext
    intro p
    exact eq p.val p.property

/-- Below every pair of prescribed neighborhoods the original source map
restricts to an actual map of open boxes that induces an isomorphism at
all degrees. The boxes are chosen once for all those degrees. -/
theorem cofinal_open_slice (same : K ∘ f.f =ᶠ[𝓝 a] F) (U : Neighborhood a) (W : Neighborhood b) :
    ∃ (i : RadiusPair A) (j : RadiusPair B),openPatch A i ⊆ U.val ∧ openPatch B j ⊆ W.val ∧
      ∃ (within : openPatch A i ⊆ f.domain) (hit : MapsTo f.f (openPatch A i) (openPatch B j)),
        (f.pairMap within hit ≫ openRead B hb j = openRead A ga i) ∧
        ∀ k,IsIso ((integral k).map (f.pairMap within hit)) := by
  let j := (fit B W).val
  let T : Neighborhood b := ⟨openPatch B j,(openPatch_open B j).mem_nhds (openPatch_center B j)⟩
  let N : Neighborhood a := ⟨U.val ∩ (f.pre T).val ∩ {p | K (f.f p)=F p},
    inter_mem (inter_mem U.property (f.pre T).property) same⟩
  let i := (fit A N).val
  have small : openPatch A i ⊆ N.val := (openPatch_subset A i).trans (fit A N).property
  have within : openPatch A i ⊆ f.domain := fun _ hp => (small hp).1.2.1
  have hit : MapsTo f.f (openPatch A i) (openPatch B j) := fun _ hp => (small hp).1.2.2
  have sq := open_patch_square A B ga hb f i j within hit (fun _ hp => (small hp).2)
  refine ⟨i,j,fun _ hp => (small hp).1.1,(openPatch_subset B j).trans (fit B W).property,within,hit,sq,?_⟩
  intro k
  let R := (integral k).map (openRead B hb j)
  let S := (integral k).map (openRead A ga i)
  letI : IsIso R := openRead_isIso B hb j k
  letI : IsIso S := openRead_isIso A ga i k
  have factor : (integral k).map (f.pairMap within hit) ≫ R = S := by
    change (integral k).map (f.pairMap within hit) ≫ (integral k).map (openRead B hb j) = _
    rw [← (integral k).map_comp,sq]
  have eq : (integral k).map (f.pairMap within hit) = S ≫ inv R := by rw [←factor,Category.assoc,IsIso.hom_inv_id,Category.comp_id]
  rw [eq]
  infer_instance

end Coordinates

section Realization

variable {P X : Type} [TopologicalSpace P] [TopologicalSpace X] (e : OpenPartialHomeomorph P X)
  (W : Set X) (U : Set P)

def realized : Set W := (Subtype.val : W → X) ⁻¹' (e.target ∩ e.symm ⁻¹' U)

theorem realized_open (op : IsOpen U) : IsOpen (realized e W U) :=
  (e.symm.continuousOn.isOpen_inter_preimage e.open_target op).preimage continuous_subtype_val

/-- The chosen coordinate patch and its actual image inside the retained
ambient space are homeomorphic by the original parameter chart. -/
def realizeChart (source : U⊆e.source) (keep : MapsTo e U W) : U ≃ₜ realized e W U where
  toFun p := ⟨⟨e p.val,keep p.property⟩,e.map_source (source p.property),
    (congrArg (fun y => y ∈ U) (e.left_inv (source p.property))).mpr p.property⟩
  invFun q := ⟨e.symm q.val.val,q.property.2⟩
  left_inv p := Subtype.ext (e.left_inv (source p.property))
  right_inv q := Subtype.ext (Subtype.ext (e.right_inv q.property.1))
  continuous_toFun := ((e.continuousOn.comp_continuous continuous_subtype_val
    (fun p : U => source p.property)).subtype_mk _).subtype_mk _
  continuous_invFun := (e.symm.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
    (fun q : realized e W U => q.property.1)).subtype_mk _

theorem realized_center {a : P} {w : W} (source : a∈e.source) (eq : e a=w.val) (mem : a∈U) :
    w∈realized e W U := by
  change w.val∈e.target ∧ e.symm w.val∈U
  rw [←eq]
  exact ⟨e.map_source source,(e.left_inv source).symm ▸ mem⟩

/-- Shrinking the coordinate patch inside the actual requested
neighborhood before applying the hemisphere chart gives a patch inside
that neighborhood on the retained space. -/
theorem realized_subset (N : Set W) (inside : ∀ p∈U,∀ h : e p∈W,(⟨e p,h⟩ : W)∈N) :
    realized e W U⊆N := by
  intro w hw
  have eq : e (e.symm w.val)=w.val := e.right_inv hw.1
  have h := inside _ hw.2 (eq.symm ▸ w.property)
  exact (show (⟨e (e.symm w.val),eq.symm ▸ w.property⟩ : W)=w from Subtype.ext eq) ▸ h

theorem coordinate_neighborhood {a : P} {w : W} (src : a∈e.source) (center : e a=w.val)
    (retained : W∈𝓝 w.val) (N : Neighborhood w) :
    {p | p∈e.source ∧ e p∈W ∧ ∀ h : e p∈W,(⟨e p,h⟩ : W)∈N.val}∈𝓝 a := by
  classical
  let lift (y : X) : W := if hy : y∈W then ⟨y,hy⟩ else w
  have eq (y : X) (hy : y∈W) : lift y=⟨y,hy⟩ := by simp [lift,hy]
  have ct : ContinuousOn lift W := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have id' : W.domRestrict lift=id := funext fun y => eq y.val y.property
    rw [id']
    exact continuous_id
  have into : Tendsto e (𝓝 a) (𝓝 w.val) := center ▸ (e.continuousAt src).tendsto
  have ht : Tendsto lift (𝓝 w.val) (𝓝 (lift w.val)) := (ct.continuousAt retained).tendsto
  rw [show lift w.val = w from eq w.val w.property] at ht
  filter_upwards [e.open_source.mem_nhds src,into retained,into (ht N.property)] with p hs hw hv
  exact ⟨hs,hw,fun hp => eq (e p) hp ▸ hv⟩

end Realization
end CriticalEmbedding.Coefficients.NormalSlicePatches
