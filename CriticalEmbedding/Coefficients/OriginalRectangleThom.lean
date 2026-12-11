import CriticalEmbedding.Coefficients.NormalProductHomology
import CriticalEmbedding.Coefficients.OriginalNormalProductComparison
import CriticalEmbedding.Coefficients.OrientationTotalPullback

/-!
# The signed Thom map on original residual rectangles

The base of a rectangle is its zero section in the original
discriminant. Shrinking about its center puts that whole section
in one actual orientation-cover chart. The product operator is
then moved by the normal clamp and the inverse of the residual
chart into the original relative pair.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.OriginalRectangleThom

open CategoryTheory CategoryTheory.Limits Set Function Filter
open SignedSingular SingularSubdivision SingularSubdivision.Realization SingularChainComparison NormalChains
open IntegralHomologyComparison SignedNormalChainComparison NormalProductHomology
open NormalProductPatches LocalRelativeHomology NormalDisk FlagStarRows.ClosedIncidence ResidualHomologyPatch ResidualPatchOrientation
open OriginalNormalProductComparison IntegralOrientationCover
open scoped Classical Topology Simplicial

variable {X B D : TopCat.{0}} {τ : X ⟶ X} {c : ℕ} {P Q : TopPair.{0}}

theorem induced_move (f : P ⟶ Q) (A : Operator τ c P) (k : ℕ) :
    induced (move f A) k=induced A k ≫ (LocalRelativeHomology.integral (c+k)).map f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let e := ShortComplex.homologyMapIso (chainAt (SignedChainComplex.complex τ) k)
  obtain ⟨z,hz⟩ := represented_surjective (SourceCut τ k) (e.hom x)
  change (readIso Q (c+k)).hom (ShortComplex.homologyMap (arrow (move f A) k) (e.hom x))=
    (LocalRelativeHomology.integral (c+k)).map f
      ((readIso P (c+k)).hom (ShortComplex.homologyMap (arrow A k) (e.hom x)))
  rw [← hz,represented_move,represented_move]
  exact classOf_send f (c+k) (outputCycle A k z)

private theorem operator_ext {A D : Operator τ c P} (eq : ∀ k x,A.value k x=D.value k x) : A=D := by
  cases A with
  | mk a az ab =>
    cases D with
    | mk d dz db =>
      have e : a=d := funext fun k => LinearMap.ext (eq k)
      cases e
      rfl

theorem forget_base (τ : X ⟶ X) (p : X ⟶ B) (g : B ⟶ D) (χ : C(X,Sheet))
    (overBase : ∀ x,p (τ x)=p x) (opposite : ∀ x,χ (τ x)=flip (χ x)) (k : ℕ) (q : ChainGroup τ k) :
    LocalSignedNormalProduct.forget τ (p ≫ g) χ (fun x => congrArg g (overBase x)) opposite k q=
      push g k (LocalSignedNormalProduct.forget τ p χ overBase opposite k q) := by
  obtain ⟨z,rfl⟩ := projection_surjective τ k q
  change LocalSignedNormalProduct.weighted (p ≫ g) χ k z=push g k (LocalSignedNormalProduct.weighted p χ k z)
  refine on_atoms (LocalSignedNormalProduct.weighted (p ≫ g) χ k)
    ((push g k).comp (LocalSignedNormalProduct.weighted p χ k)) ?_ z
  intro σ
  change LocalSignedNormalProduct.weighted (p ≫ g) χ k (atom σ)=push g k (LocalSignedNormalProduct.weighted p χ k (atom σ))
  rw [LocalSignedNormalProduct.weighted_atom,LocalSignedNormalProduct.weighted_atom,map_zsmul,push_atom,post_comp]

variable (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

theorem product_base (τ : X ⟶ X) (p : X ⟶ B) (g : B ⟶ D) (χ : C(X,Sheet))
    (overBase : ∀ x,p (τ x)=p x) (opposite : ∀ x,χ (τ x)=flip (χ x))
    (c : ℕ) (pos : 0<c) (dim : Module.finrank ℝ Y=c) (h : Group (LocalRelativeHomology.normalPair Y) c) :
    LocalSignedNormalProduct.product τ (p ≫ g) χ (fun x => congrArg g (overBase x)) opposite Y c pos dim h=
      move (tubeArrow Y g) (LocalSignedNormalProduct.product τ p χ overBase opposite Y c pos dim h) := by
  apply operator_ext
  intro k q
  change lift Y c k (fundamental Y c pos dim h k) D
      (LocalSignedNormalProduct.forget τ (p ≫ g) χ _ _ k q)=
    (relativeMap (tubeArrow Y g)).f (c+k) (lift Y c k (fundamental Y c pos dim h k) B
      (LocalSignedNormalProduct.forget τ p χ _ _ k q))
  rw [forget_base,lift_natural]

def productBaseIso (e : B ≃ₜ D) : NormalTube Y B ≅ NormalTube Y D where
  hom := tubeArrow Y (TopCat.ofHom (⟨e,e.continuous⟩ : C(B,D)))
  inv := tubeArrow Y (TopCat.ofHom (⟨e.symm,e.symm.continuous⟩ : C(D,B)))
  hom_inv_id := by
    apply MorphismProperty.Arrow.Hom.ext
    · apply TopCat.ext
      intro x
      exact Subtype.ext (Prod.ext (e.symm_apply_apply _) rfl)
    · apply TopCat.ext
      intro x
      exact Prod.ext (e.symm_apply_apply _) rfl
  inv_hom_id := by
    apply MorphismProperty.Arrow.Hom.ext
    · apply TopCat.ext
      intro x
      exact Subtype.ext (Prod.ext (e.apply_symm_apply _) rfl)
    · apply TopCat.ext
      intro x
      exact Prod.ext (e.apply_symm_apply _) rfl

def conjugateContraction (e : B ≃ₜ D) (d : D)
    (H : TopCat.Homotopy (TopCat.ofHom (ContinuousMap.const D d)) (𝟙 D)) :
    TopCat.Homotopy (TopCat.ofHom (ContinuousMap.const B (e.symm d))) (𝟙 B) where
  toFun u := e.symm (H (u.1,e u.2))
  continuous_toFun := e.symm.continuous.comp (H.continuous.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd)))
  map_zero_left x := congrArg e.symm (H.map_zero_left (e x))
  map_one_left x := (congrArg e.symm (H.map_one_left (e x))).trans (e.symm_apply_apply x)

variable {Y}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {F : V → Y} {a : V} {N : Set V} (H : ResidualCoordinates F a N) (U : Set V)
  (good : ∀ p∈H.chart.source,p∈U ↔ (H.chart p).2≠0)
  {s r : ℝ}

local notation "TBase" => TopCat.of (Base (F := F) (a := a) s)

private def centerPoint (hs : 0<s) : TBase := ⟨0,Metric.mem_ball_self hs⟩

private def slide (hs : 0<s) : TopCat.Homotopy
    (TopCat.ofHom (ContinuousMap.const TBase (centerPoint (F := F) (a := a) hs))) (𝟙 TBase) :=
  convexPatch _ (convex_ball _ _) _

theorem intoRectangle_isIso (hs : 0<s) (hr : 0<r) (box : Box H s r) (k : ℕ) :
    IsIso ((LocalRelativeHomology.integral k).map (intoRectangle H U good hr box)) := by
  let G := LocalRelativeHomology.integral k
  let f := intoRectangle H U good hr box
  let g := ResidualHomologyPatch.read H U good s r
  let p := NormalProductPatches.projection TBase (deletedNormal Y)
  have square : G.map f ≫ G.map g=G.map p := by
    have rt : G.map (diskRetraction Y r hr ≫ diskInclusion Y r) =
        𝟙 (G.obj (LocalRelativeHomology.normalPair Y)) :=
      (G.map_comp (diskRetraction Y r hr) (diskInclusion Y r)).trans
        (diskInclusionIso Y r hr IntObject k).inv_hom_id
    rw [← G.map_comp]
    dsimp only [f,g]
    rw [read_after_clamp H U good hr box]
    exact (G.map_comp p (diskRetraction Y r hr ≫ diskInclusion Y r)).trans
      ((congrArg (fun m : G.obj (LocalRelativeHomology.normalPair Y) ⟶
        G.obj (LocalRelativeHomology.normalPair Y) => G.map p ≫ m) rt).trans (Category.comp_id _))
  have readIso : IsIso (G.map g) := by
    change IsIso ((LocalRelativeHomology.integral k).map (ResidualHomologyPatch.read H U good s r))
    rw [← fullIso_hom H U good s r hs hr box k]
    infer_instance
  letI := readIso
  letI : IsIso (G.map p) := (show IsIso (tubeIso TBase (deletedNormal Y)
    (centerPoint (F := F) (a := a) hs) (slide (F := F) (a := a) hs) IntObject k).hom from inferInstance)
  have eq : G.map f=G.map p ≫ inv (G.map g) := by rw [← square,Category.assoc,IsIso.hom_inv_id,Category.comp_id]
  change IsIso (G.map f)
  rw [eq]
  infer_instance

def stratumSection (hr : 0<r) (box : Box H s r) : C(TBase,(Uᶜ : Set V)) := by
  let e := productCoordinates H s r box
  let zero : Disk Y r := ⟨0,Metric.mem_closedBall_self hr.le⟩
  let v (t : TBase) := e.symm (t,zero)
  have hc : Continuous v := e.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have mem (t : TBase) : (v t).val ∈ (Uᶜ : Set V) := by
    intro ht
    have nz := (good _ (v t).property.1).mp ht
    have eq := congrArg (fun p : TBase × Disk Y r => p.2.val) (e.apply_symm_apply (t,zero))
    exact nz eq
  exact ⟨fun t => ⟨(v t).val,mem t⟩,(continuous_subtype_val.comp hc).subtype_mk mem⟩

theorem section_in_patch (hr : 0<r) (box : Box H s r) (t : TBase) :
    (stratumSection H U good hr box t).val∈patch H s r :=
  ((productCoordinates H s r box).symm (t,(⟨0,Metric.mem_closedBall_self hr.le⟩ : Disk Y r))).property

variable {ι : Type} {L : (Uᶜ : Set V) → Type} [∀ b,AddCommGroup (L b)]
  (T : Atlas (ι := ι) L)

theorem cofinal_chart (W : Set V) (hnear : W∈𝓝 a) :
    ∃ (i : ι) (s r : ℝ) (hs : 0<s) (hr : 0<r) (box : Box H s r),
      patch H s r⊆W ∧ ∀ t,stratumSection H U good hr box t∈T.domain i := by
  have miss : a∉U := by
    intro ha
    have nz := (good _ H.center).mp ha
    rw [H.at_center] at nz
    exact nz rfl
  let o : (Uᶜ : Set V) := ⟨a,miss⟩
  let i := T.atPoint o
  obtain ⟨δ,hδ,ball⟩ := Metric.isOpen_iff.mp (T.opens i) o (T.contains o)
  obtain ⟨s,r,hs,hr,box,sub⟩ := cofinal H (inter_mem hnear (Metric.ball_mem_nhds a hδ))
  refine ⟨i,s,r,hs,hr,box,fun _ hp => (sub hp).1,?_⟩
  intro t
  apply ball
  exact (sub (section_in_patch H U good hr box t)).2

def fullChart {A : TopCat.{0}} {κ : Type} {K : A → Type} [∀ x,AddCommGroup (K x)]
    (T : Atlas (ι := κ) K) (i : κ) (all : ∀ x,x∈T.domain i) : SignedNormalCharts.Patch T i ≃ₜ A where
  toFun := Subtype.val
  invFun x := ⟨x,all x⟩
  left_inv x := Subtype.ext rfl
  right_inv x := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

/-- This operator uses the pulled-back original orientation cover over
the actual zero section, including its original sheet action. -/
theorem original_isIso (i : ι) (hs : 0<s) (hr : 0<r) (box : Box H s r)
    (inside : ∀ v,stratumSection H U good hr box v∈T.domain i)
    (c : ℕ) (pos : 0<c) (b : Module.Basis (Fin c) ℝ Y) (k : ℕ) :
    let f := stratumSection H U good hr box
    let A := T.pulled f f.continuous
    let e := fullChart (A := TBase) A i inside
    let p := SignedNormalCharts.base A i ≫ TopCat.ofHom (⟨e,e.continuous⟩ : C(SignedNormalCharts.Patch A i,TBase))
    let χ := SignedNormalCharts.sign A i
    let τ := SignedNormalCharts.deck A i
    IsIso (induced (original H U good τ p χ (fun x => congrArg e (SignedNormalCharts.over_chart A i x))
      (SignedNormalCharts.flip_chart A i) c pos (by simpa using Module.finrank_eq_card_basis b)
      ((SignedNormalCharts.normalRead Y pos b).symm 1) hr box) k) := by
  let f := stratumSection H U good hr box
  let A := T.pulled f f.continuous
  let e := fullChart (A := TBase) A i inside
  let p := SignedNormalCharts.base A i
  let g := TopCat.ofHom (⟨e,e.continuous⟩ : C(SignedNormalCharts.Patch A i,TBase))
  let τ := SignedNormalCharts.deck A i
  let χ := SignedNormalCharts.sign A i
  let S := SignedNormalCharts.product A Y i c pos b
  let R := intoRectangle H U good hr box
  have op : original H U good τ (p ≫ g) χ (fun x => congrArg g (SignedNormalCharts.over_chart A i x))
      (SignedNormalCharts.flip_chart A i) c pos (by simpa using Module.finrank_eq_card_basis b)
      ((SignedNormalCharts.normalRead Y pos b).symm 1) hr box=move R (move (tubeArrow Y g) S) := by
    unfold original
    rw [product_base]
    rfl
  change IsIso (induced _ k)
  rw [op,induced_move,induced_move]
  letI : IsIso (induced S k) := product_isIso A i Y c pos b k
  letI : IsIso ((LocalRelativeHomology.integral (c+k)).map (tubeArrow Y g)) :=
    (show IsIso ((LocalRelativeHomology.integral (c+k)).mapIso (productBaseIso Y e)).hom from inferInstance)
  letI : IsIso ((LocalRelativeHomology.integral (c+k)).map R) := intoRectangle_isIso H U good hs hr box (c+k)
  infer_instance

end CriticalEmbedding.Coefficients.OriginalRectangleThom
