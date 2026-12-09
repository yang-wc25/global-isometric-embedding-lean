import CriticalEmbedding.SignedPencils.P03.AnalyticCubicFailureCharts
import CriticalEmbedding.SignedPencils.P03.InstalledSchurFailureWitness
import CriticalEmbedding.SignedPencils.P03.ImmersedProjectiveStrata

/-!
# Normalized charts for the material cubic failure cone

At every regular direction the radial vector contributes nothing to
the Schur derivative. The full rank equation can therefore be solved
on the affine chart of any functional taking the value one there. Its
inverse reads every nearby point of the original normalized rank
locus. This lets the countable chart election take place in the
ambient material direction space.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Filter Topology Submodule SignedPencilScratch GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open scoped ContDiff

universe u

section Normal

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private theorem read_injective_fderiv {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {m : ℕ} (φ : RealChartSpace m → D) (read : D →L[ℝ] RealChartSpace m)
    (x : RealChartSpace m) (ha : DifferentiableAt ℝ φ x) (he : ∀ᶠ z in 𝓝 x, read (φ z)=z) :
    Function.Injective (fderiv ℝ φ x) := by
  have hd := read.hasFDerivAt.comp x ha.hasFDerivAt
  have hid : HasFDerivAt id (read.comp (fderiv ℝ φ x)) x :=
    hd.congr_of_eventuallyEq (he.mono fun _ h => h.symm)
  have hder := hid.unique (hasFDerivAt_id x)
  intro v w h
  exact (DFunLike.congr_fun hder v).symm.trans ((congrArg read h).trans (DFunLike.congr_fun hder w))

/-- Surjectivity on any test plane implies surjectivity on the
tangent space of the normalized affine hyperplane at this point. -/
theorem normalized_kernel_schur_onto (A : X →L[ℝ] (X →L[ℝ] H)) (P : Submodule ℝ X)
    (ell : StrongDual ℝ X) (x : X) (hx : ell x=1)
    (hσ : Function.Surjective ((rankQNormalBlock (A x)).comp (A.comp P.subtypeL))) :
    Function.Surjective ((rankQNormalBlock (A x)).comp (A.comp ell.ker.subtypeL)) := by
  let L := (rankQNormalBlock (A x)).comp A
  have hzero : L x=0 := rankQBlockD_self _
  intro y
  obtain ⟨w,hw⟩ := hσ y
  let v : ell.ker := ⟨(w : X) - ell w • x,by change ell ((w : X)-ell w • x)=0; simp [hx]⟩
  refine ⟨v,?_⟩
  change L ((w : X)-ell w • x)=y
  rw [map_sub,map_smul]
  apply ContinuousLinearMap.ext
  intro k
  have hk : L x k = 0 := DFunLike.congr_fun hzero k
  change L (w : X) k - ell w • L x k = y k
  rw [hk,smul_zero,sub_zero]
  exact DFunLike.congr_fun hw k

/-- The chart represents every nearby normalized exact-rank point
at the fixed affine pivot. The original terminal plane remains Schur
surjective on the whole chart. -/
theorem normalized_exact_corank_chart (A : X →L[ℝ] (X →L[ℝ] H)) (P : Submodule ℝ X)
    (hsquare : finrank ℝ X=finrank ℝ H) (ell : StrongDual ℝ X) (x : X)
    (hx : ell x=1) {r : ℕ} (hr : finrank ℝ (A x).ker=r)
    (hσ : Function.Surjective ((rankQNormalBlock (A x)).comp (A.comp P.subtypeL))) :
    let d := finrank ℝ X-1-r*r
    ∃ (N : Set X) (U : Set (RealChartSpace d)) (φ : RealChartSpace d → ell.ker),
      IsOpen N ∧ x ∈ N ∧ IsOpen U ∧ (0 : RealChartSpace d) ∈ U ∧ φ 0=0 ∧
      AnalyticOnNhd ℝ φ U ∧ (∀ y ∈ U, Function.Injective (fderiv ℝ φ y)) ∧
      (∀ y ∈ U, finrank ℝ (A (x+(φ y : X))).ker=r ∧
        Function.Surjective ((rankQNormalBlock (A (x+(φ y : X)))).comp (A.comp P.subtypeL))) ∧
      ∀ y ∈ N, ell y=1 → finrank ℝ (A y).ker=r → ∃ t ∈ U, x+(φ t : X)=y := by
  let G := {v : ell.ker | Function.Surjective ((rankQNormalBlock (A (x+(v:X)))).comp (A.comp P.subtypeL))}
  have hG : IsOpen G := (isOpen_surjective_angular_normal (A.comp P.subtypeL)).preimage
    (A.continuous.comp (continuous_const.add ell.ker.subtypeL.continuous))
  have h₀ : (0 : ell.ker) ∈ G := by
    have he : x + ((0 : ell.ker) : X) = x := add_zero x
    exact (congrArg (fun w : X => Function.Surjective
      ((rankQNormalBlock (A w)).comp (A.comp P.subtypeL))) he).mpr hσ
  obtain ⟨d,hd,φ,read,U,O,hu,hu₀,ho,ho₀,hsub,hφ,ha,hbij,hread,_⟩ :=
    exists_exact_corank_sheet_coordinates (A x) hsquare hr (A.comp ell.ker.subtypeL)
      (normalized_kernel_schur_onto A P ell x hx hσ) G (hG.mem_nhds h₀)
  have hs : Function.Surjective ell := fun t => ⟨t • x,by rw [map_smul,hx,smul_eq_mul,mul_one]⟩
  have hdim := ell.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_self] at hdim
  have he : d=finrank ℝ X-1-r*r := by omega
  subst d
  obtain ⟨L,hL⟩ := ell.ker.exists_isCompl
  let π := (ell.ker.projectionOnto L hL).toContinuousLinearMap
  let N := (fun y => π (y-x)) ⁻¹' O
  have hN : IsOpen N := ho.preimage (π.continuous.comp (continuous_id.sub continuous_const))
  refine ⟨N,U,φ,hN,by simpa only [N,mem_preimage,sub_self,map_zero] using ho₀,
    hu,hu₀,hφ,ha,?_,?_,?_⟩
  · intro y hy
    apply read_injective_fderiv φ read y (ha y hy).differentiableAt
    filter_upwards [hu.mem_nhds hy] with z hz
    exact hread z hz
  · intro y hy
    obtain ⟨hm,hker⟩ := hbij.mapsTo hy
    exact ⟨by rw [map_add]; exact hker,hsub hm⟩
  · intro y hy hel hker
    let w : ell.ker := ⟨y-x,by change ell (y-x)=0; rw [map_sub,hel,hx,sub_self]⟩
    have hπ : π (y-x)=w := ell.ker.projectionOnto_apply_left hL w
    have hm : w ∈ O := hπ ▸ hy
    have hval : x+(w:X)=y := by change x+(y-x)=y; abel
    have hk : finrank ℝ (A x+(A.comp ell.ker.subtypeL) w).ker=r := by
      change finrank ℝ (A x+A (w:X)).ker=r
      rw [← map_add,hval]
      exact hker
    obtain ⟨t,ht,he⟩ := hbij.surjOn ⟨hm,hk⟩
    exact ⟨t,ht,(congrArg (fun v : ell.ker => x+(v:X)) he).trans hval⟩

end Normal

section Cone

variable {X : Type u} {H E J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [AddCommGroup E] [Module ℝ E]
    (A : X →L[ℝ] (X →L[ℝ] H)) (P : Submodule ℝ X)
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (β : J → X) (mask : J → ℝ) {r : ℕ}

private theorem translated_ker_chart_immersive {m : ℕ} (l : StrongDual ℝ X)
    (u : X) (φ : RealChartSpace m → l.ker) (z : RealChartSpace m)
    (ha : AnalyticAt ℝ φ z) (hi : Function.Injective (fderiv ℝ φ z)) :
    Function.Injective (fderiv ℝ (fun y => u+(φ y : X)) z) := by
  have hd : HasFDerivAt (fun y => u + (φ y : X)) (l.ker.subtypeL.comp (fderiv ℝ φ z)) z :=
    (l.ker.subtypeL.hasFDerivAt.comp z ha.differentiableAt.hasFDerivAt).const_add u
  rw [hd.fderiv]
  exact l.ker.subtype_injective.comp hi

/-- Regular projective equations for the failures met by one actual
affine rank chart. The fiber of each conic projection has already
been accounted for by the normalization. -/
private theorem local_cubic_cone_equations {d : ℕ}
    (ell : StrongDual ℝ X) (x : X) (hx : ell x=1) (U : Set (RealChartSpace d)) (hU : IsOpen U)
    (φ : RealChartSpace d → ell.ker) (ha : AnalyticOnNhd ℝ φ U)
    (hi : ∀ z ∈ U, Function.Injective (fderiv ℝ φ z))
    (hL : ∀ z ∈ U, finrank ℝ (leftAt W C (x+(φ z : X)))=r)
    (hR : ∀ z ∈ U, finrank ℝ (rightAt W C (x+(φ z : X)))=r)
    (hdim : d=finrank ℝ X-1-r*r)
    (hdense : ∀ V : Set (RealChartSpace d), IsOpen V → V.Nonempty → V ⊆ U →
      ∃ z ∈ V, ¬ allPairsCubicFailure W C (x+(φ z : X)) β mask) :
    ∃ (I : Type) (_ : Countable I) (c : I → ℕ) (O : I → Set X) (ρ : ∀ i, X → RealChartSpace (c i)),
      (∀ i, r*r < c i ∧ IsOpen (O i) ∧ ContDiffOn ℝ ∞ (ρ i) (O i) ∧
        (∀ y ∈ O i, Function.Surjective (fderiv ℝ (ρ i) y)) ∧
        (∀ t : ℝ, t ≠ 0 → ∀ y, t • y ∈ O i ↔ y ∈ O i) ∧
        ∀ t : ℝ, t ≠ 0 → ∀ y, ρ i (t • y)=ρ i y) ∧
      ∀ z ∈ U, allPairsCubicFailure W C (x+(φ z : X)) β mask →
        ∀ t : ℝ, t ≠ 0 → ∃ i, t • (x+(φ z : X)) ∈ O i ∧ ρ i (t • (x+(φ z : X)))=0 := by
  classical
  let ψ := fun y => x+(φ y : X)
  have hψ : AnalyticOnNhd ℝ ψ U :=
    fun y hy => analyticAt_const.add ((ell.ker.subtypeL.analyticAt _).comp (ha y hy))
  obtain ⟨I,hI,b,hd,hcov⟩ := analytic_cubic_failures_countable_hypersurfaces W C β mask U hU ψ hψ hL hR hdense
  letI : Countable I := hI
  let f := fun i => φ ∘ (b i).map
  have hf (i) : AnalyticOnNhd ℝ (f i) (b i).domain := fun y hy =>
    (ha _ ((hd i).2 (mem_image_of_mem _ hy))).comp ((b i).analytic y hy)
  have himm (i) (y) (hy : y ∈ (b i).domain) : Function.Injective (fderiv ℝ (f i) y) := by
    have hb := (hd i).2 (mem_image_of_mem _ hy)
    change Function.Injective (fderiv ℝ (φ ∘ (b i).map) y)
    rw [fderiv_comp y (ha _ hb).differentiableAt ((b i).analytic y hy).differentiableAt]
    exact (hi _ hb).comp ((b i).immersive y hy)
  choose S c O ρ hS hs hcover using fun i => immersedProjectiveStratum_countable_conic_equations ell x hx
    (b i).domain (b i).isOpen_domain (f i) (fun y hy => (hf i y hy).contDiffAt.contDiffWithinAt) (himm i)
  letI : ∀ i, Countable (S i) := fun i => (hS i).to_subtype
  let T := (i : I) × S i
  refine ⟨T,inferInstance,fun t => c t.1 t.2,fun t => O t.1 t.2,fun t => ρ t.1 t.2,?_,?_⟩
  · intro t
    obtain ⟨hγ,ho,hsmo,hsub,hray,heq⟩ := hs t.1 t.2
    have hbranch : (b t.1).dim + 1 = d := (hd t.1).1
    have hamb : (b t.1).dim + c t.1 t.2 + 1 = finrank ℝ X := hγ
    have hcodim : r*r < c t.1 t.2 := by omega
    exact ⟨hcodim,ho,hsmo,hsub,hray,heq⟩
  · intro z hz hbad t ht
    obtain ⟨i,y,hy,he⟩ := hcov z hz hbad
    obtain ⟨j,hj,hz'⟩ := (hcover i (t • (x+(φ z : X)))).mp
      ⟨y,hy,t,ht,by change t • (x+(φ z : X))=t • (x+(φ ((b i).map y) : X)); rw [he]⟩
    exact ⟨⟨i,j⟩,hj,hz'⟩

/-- A fixed coordinate normal covers the entire original regular rank
locus, allowing a different Schur pivot at each of its points. The
only patch witness used here is the full-dimensional one supplied by
the original rotation election. -/
theorem normalized_cubic_failure_cone_atlas
    (hsq : finrank ℝ X=finrank ℝ H) (hC : finrank ℝ C.ker=finrank ℝ X)
    (hright : ∀ x, finrank ℝ (rightAt W C x)=finrank ℝ (A x).ker)
    (hschur : ∀ x, Function.Surjective ((rankQNormalBlock (A x)).comp (A.comp P.subtypeL)) ↔
      Function.Surjective (intrinsicTerminalSchur W P C x))
    (ell : StrongDual ℝ X)
    (hwitness : let d := finrank ℝ X-1-r*r
      ∀ (U : Set (RealChartSpace d)) (ψ : RealChartSpace d → X), IsOpen U → U.Nonempty →
        ContDiffOn ℝ ∞ ψ U → (∀ z ∈ U, Function.Injective (fderiv ℝ ψ z)) →
        (∀ z ∈ U, ell (ψ z)=1) → (∀ z ∈ U, finrank ℝ (rightAt W C (ψ z))=r) →
        (∀ z ∈ U, Function.Surjective (intrinsicTerminalSchur W P C (ψ z))) →
        ∃ z ∈ U, ¬ allPairsCubicFailure W C (ψ z) β mask) :
    ∃ (I : Type u) (_ : Countable I) (c : I → ℕ) (O : I → Set X) (ρ : ∀ i, X → RealChartSpace (c i)),
      (∀ i, r*r < c i ∧ IsOpen (O i) ∧ ContDiffOn ℝ ∞ (ρ i) (O i) ∧
        (∀ y ∈ O i, Function.Surjective (fderiv ℝ (ρ i) y)) ∧
        (∀ t : ℝ, t ≠ 0 → ∀ y, t • y ∈ O i ↔ y ∈ O i) ∧
        ∀ t : ℝ, t ≠ 0 → ∀ y, ρ i (t • y)=ρ i y) ∧
      ∀ x, ell x=1 → finrank ℝ (A x).ker=r →
        Function.Surjective ((rankQNormalBlock (A x)).comp (A.comp P.subtypeL)) →
        allPairsCubicFailure W C x β mask →
        ∀ t : ℝ, t ≠ 0 → ∃ i, t • x ∈ O i ∧ ρ i (t • x)=0 := by
  classical
  let R := {x : X | ell x=1 ∧ finrank ℝ (A x).ker=r ∧
    Function.Surjective ((rankQNormalBlock (A x)).comp (A.comp P.subtypeL))}
  choose N U φ hN h₀ hU hU₀ hφ ha hi hγ hcover using fun x : R =>
    normalized_exact_corank_chart A P hsq ell x.val x.property.1 x.property.2.1 x.property.2.2
  obtain ⟨S,hS,hunion⟩ := TopologicalSpace.isOpen_iUnion_countable N hN
  letI : Countable S := hS.to_subtype
  let ψ := fun (i : S) (z : RealChartSpace (finrank ℝ X-1-r*r)) => i.val.val + (φ i.val z : X)
  have hr (i : S) (z) (hz : z ∈ U i.val) : finrank ℝ (rightAt W C (ψ i z))=r :=
    (hright _).trans (hγ i.val z hz).1
  have hl (i : S) (z) (hz : z ∈ U i.val) : finrank ℝ (leftAt W C (ψ i z))=r :=
    (CriticalEmbedding.SignedPencils.P02.held_left_right_finrank_eq W C rfl hC _).trans (hr i z hz)
  have hden (i : S) (V) (hv : IsOpen V) (hn : V.Nonempty) (hs : V ⊆ U i.val) :
      ∃ z ∈ V, ¬ allPairsCubicFailure W C (ψ i z) β mask := by
    apply hwitness V (ψ i) hv hn
    · exact fun z hz => (analyticAt_const.add
        ((ell.ker.subtypeL.analyticAt _).comp (ha i.val z (hs hz)))).contDiffAt.contDiffWithinAt
    · exact fun z hz => translated_ker_chart_immersive ell i.val.val (φ i.val) z
        (ha i.val z (hs hz)) (hi i.val z (hs hz))
    · intro z _
      change ell (i.val.val+(φ i.val z : X))=1
      have hz : ell (φ i.val z : X) = 0 := (φ i.val z).property
      rw [map_add,i.val.property.1,hz,add_zero]
    · exact fun z hz => hr i z (hs hz)
    · exact fun z hz => (hschur _).mp (hγ i.val z (hs hz)).2
  choose I hI c O ρ hg hrep using fun i : S =>
    local_cubic_cone_equations W C β mask ell i.val.val i.val.property.1 (U i.val) (hU i.val)
      (φ i.val) (ha i.val) (hi i.val) (hl i) (hr i) rfl (hden i)
  letI : ∀ i, Countable (I i) := hI
  let T := (i : S) × I i
  refine ⟨T,inferInstance,fun a => c a.1 a.2,fun a => O a.1 a.2,fun a => ρ a.1 a.2,fun a => hg a.1 a.2,?_⟩
  intro x hx hker hσ hbad t ht
  let a : R := ⟨x,hx,hker,hσ⟩
  have hm : x ∈ ⋃ i ∈ S, N i := by
    rw [hunion]
    exact mem_iUnion.mpr ⟨a,h₀ a⟩
  obtain ⟨i,hh⟩ := mem_iUnion.mp hm
  obtain ⟨his,hin⟩ := mem_iUnion.mp hh
  let j : S := ⟨i,his⟩
  obtain ⟨z,hz,he⟩ := hcover i x hin hx hker
  have hpoint : ψ j z = x := he
  have hb : allPairsCubicFailure W C (ψ j z) β mask :=
    (congrArg (fun w : X => allPairsCubicFailure W C w β mask) hpoint).mpr hbad
  obtain ⟨m,hm,hz'⟩ := hrep j z hz hb t ht
  change t • ψ j z ∈ O j m at hm
  change ρ j m (t • ψ j z) = 0 at hz'
  rw [hpoint] at hm hz'
  exact ⟨⟨j,m⟩,hm,hz'⟩

end Cone

section Finite

variable {X : Type u} {H E J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [AddCommGroup E] [Module ℝ E]
    (A : X →L[ℝ] (X →L[ℝ] H)) (P : Submodule ℝ X)
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E) (β : J → X) (mask : J → ℝ)

private theorem scaled_kernel_eq (x : X) {s : ℝ} (hs : s ≠ 0) :
    (A (s • x)).ker=(A x).ker := by
  rw [map_smul]
  ext v
  change s • A x v=0 ↔ A x v=0
  simp [hs]

/-- The finite dual-basis normalization covers every original
nonzero direction. The same finite family of regular systems covers
all failures outside the actual restricted Schur failure cone. -/
theorem cubic_failure_cone_finite_atlas {r : ℕ}
    (hsq : finrank ℝ X=finrank ℝ H) (hC : finrank ℝ C.ker=finrank ℝ X)
    (hright : ∀ x, finrank ℝ (rightAt W C x)=finrank ℝ (A x).ker)
    (hschur : ∀ x, Function.Surjective ((rankQNormalBlock (A x)).comp (A.comp P.subtypeL)) ↔
      Function.Surjective (intrinsicTerminalSchur W P C x))
    (hwitness : let d := finrank ℝ X-1-r*r
      ∀ (U : Set (RealChartSpace d)) (ψ : RealChartSpace d → X) (ell : StrongDual ℝ X),
        IsOpen U → U.Nonempty → ContDiffOn ℝ ∞ ψ U → (∀ z ∈ U, Function.Injective (fderiv ℝ ψ z)) →
        (∀ z ∈ U, ell (ψ z)=1) → (∀ z ∈ U, finrank ℝ (rightAt W C (ψ z))=r) →
        (∀ z ∈ U, Function.Surjective (intrinsicTerminalSchur W P C (ψ z))) →
        ∃ z ∈ U, ¬ allPairsCubicFailure W C (ψ z) β mask) :
    ∃ (I : Type u) (_ : Countable I) (c : I → ℕ) (O : I → Set X) (ρ : ∀ i, X → RealChartSpace (c i)),
      (∀ i, r*r < c i ∧ IsOpen (O i) ∧ ContDiffOn ℝ ∞ (ρ i) (O i) ∧
        (∀ y ∈ O i, Function.Surjective (fderiv ℝ (ρ i) y)) ∧
        (∀ t : ℝ, t ≠ 0 → ∀ y, t • y ∈ O i ↔ y ∈ O i) ∧
        ∀ t : ℝ, t ≠ 0 → ∀ y, ρ i (t • y)=ρ i y) ∧
      ∀ x, x ≠ 0 → finrank ℝ (A x).ker=r →
        Function.Surjective ((rankQNormalBlock (A x)).comp (A.comp P.subtypeL)) →
        allPairsCubicFailure W C x β mask → ∃ i, x ∈ O i ∧ ρ i x=0 := by
  classical
  let ell := fun j : Fin (finrank ℝ X) => (finiteCubicDirectionPivot (X := X) j).read.toContinuousLinearMap
  choose I hI c O ρ hh hcover using fun j => normalized_cubic_failure_cone_atlas A P W C β mask
    hsq hC hright hschur (ell j) (fun U ψ => hwitness U ψ (ell j))
  letI : ∀ i, Countable (I i) := hI
  let T := (j : Fin (finrank ℝ X)) × I j
  refine ⟨T,inferInstance,fun j => c j.1 j.2,fun j => O j.1 j.2,fun j => ρ j.1 j.2,
    fun j => hh j.1 j.2,?_⟩
  intro x hx hr hσ hbad
  obtain ⟨i,hp⟩ := exists_finiteCubicDirectionPivot x hx
  let a := ell i x
  have ha : a ≠ 0 := hp
  let y := a⁻¹ • x
  have hy : ell i y=1 := by change ell i (a⁻¹ • x)=1; rw [map_smul,smul_eq_mul]; exact inv_mul_cancel₀ ha
  have hker : finrank ℝ (A y).ker=r := by rw [show (A y).ker=_ from scaled_kernel_eq A x (inv_ne_zero ha),hr]
  have hi := (intrinsicTerminalSchur_smul_onto W P C x (inv_ne_zero ha)).mpr ((hschur x).mp hσ)
  have hbad' := (allPairsCubicFailure_smul_iff W C x β mask (inv_ne_zero ha)).mpr hbad
  obtain ⟨j,hm,hz⟩ := hcover i y hy hker ((hschur y).mpr hi) hbad' a ha
  have he : a • y=x := by simp [y,smul_smul,ha]
  exact ⟨⟨i,j⟩,he ▸ hm,he ▸ hz⟩

end Finite

section Installed

open GlobalEmbedding.Paper CriticalEmbedding.Endpoint CriticalEmbedding.Phase1
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Incidence

variable {n : ℕ} {X : Type u} {S F Y J : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {C : S →L[ℝ] F}
    {b : Basis (Fin n) ℝ (StrongDual ℝ X)}
    {B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)}
    {D : PencilStressCoordinates n →ₗ[ℝ] Y} (a : InstalledPencilRows j C b B D)

local notation "Cov" => StrongDual ℝ X
local notation "W₀" => measuredHeldForms b B
local notation "C₀" => measuredHeldResidual b B (D.domRestrict B.ker)
local notation "A₀" => mixedStressRieszPencil j C

private theorem intrinsic_schur_iff_of_frame_readings {V Z : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup Z] [Module ℝ Z] (W : Submodule ℝ (LinearMap.BilinForm ℝ V))
    (C' : W →ₗ[ℝ] Z) (P : Submodule ℝ V) (u : V) (normal : Prop)
    (framed : ∀ {l r : ℕ} (L : Basis (Fin l) ℝ (leftAt W C' u))
      (R : Basis (Fin r) ℝ (rightAt W C' u)), normal ↔
        Function.Surjective (restrictedCubicSchur W P (fun i => ((L i : C'.ker) : W))
          (fun t => (R t : V)))) :
    normal ↔ Function.Surjective (intrinsicTerminalSchur W P C' u) := by
  classical
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
  letI : AddCommGroup C'.ker := Module.addCommMonoidToAddCommGroup ℝ
  let L := finBasis ℝ (leftAt W C' u)
  let R := finBasis ℝ (rightAt W C' u)
  let e : (leftAt W C' u →ₗ[ℝ] Module.Dual ℝ (rightAt W C' u)) ≃ₗ[ℝ]
      (Fin (finrank ℝ (leftAt W C' u)) → Fin (finrank ℝ (rightAt W C' u)) → ℝ) :=
    (L.constr ℝ).symm.trans (LinearEquiv.piCongrRight fun _ => (R.constr ℝ).symm)
  let F := restrictedCubicSchur W P (fun i => ((L i : C'.ker) : W)) (fun t => (R t : V))
  have entries (v : P) : e (intrinsicTerminalSchur W P C' u v) = F v := by
    funext i t
    rfl
  refine (framed L R).trans ⟨?_,?_⟩
  · intro h T
    obtain ⟨v,hv⟩ := h (e T)
    exact ⟨v,e.injective ((entries v).trans hv)⟩
  · intro h T
    obtain ⟨v,hv⟩ := h (e.symm T)
    exact ⟨v,(entries v).symm.trans ((congrArg e hv).trans (e.apply_symm_apply T))⟩

include a in
/-- The actual kernel-to-cokernel normal is onto exactly when the
intrinsic mixed Schur readings are onto. The row, column and both
physical kernel identifications are those of the installed pencil. -/
theorem installed_normal_iff_intrinsic_schur (P : Submodule ℝ Cov) (u : Cov) :
    Function.Surjective ((rankQNormalBlock (A₀ u)).comp ((A₀).comp P.subtypeL)) ↔
      Function.Surjective (intrinsicTerminalSchur W₀ P C₀ u) := by
  apply intrinsic_schur_iff_of_frame_readings W₀ C₀ P u
  intro l r L R
  exact installed_schur_onto_iff_framed a P u L R

include a in
/-- In the installed physical pencil the angular and corank readouts
are derived. The codimension of every ambient system is strictly
larger than the tangent cost of the corank 96 stratum. -/
theorem installed_cubic_failure_conic_atlas (P : Submodule ℝ Cov) (β : J → Cov) (mask : J → ℝ)
    (hsq : finrank ℝ (C₀).ker=finrank ℝ Cov)
    (hwitness : let d := finrank ℝ Cov-1-96*96
      ∀ (U : Set (RealChartSpace d)) (ψ : RealChartSpace d → Cov) (ell : StrongDual ℝ Cov),
        IsOpen U → U.Nonempty → ContDiffOn ℝ ∞ ψ U → (∀ z ∈ U, Function.Injective (fderiv ℝ ψ z)) →
        (∀ z ∈ U, ell (ψ z)=1) → (∀ z ∈ U, finrank ℝ (rightAt W₀ C₀ (ψ z))=96) →
        (∀ z ∈ U, Function.Surjective (intrinsicTerminalSchur W₀ P C₀ (ψ z))) →
        ∃ z ∈ U, ¬ allPairsCubicFailure W₀ C₀ (ψ z) β mask) :
    ∃ (I : Type u) (_ : Countable I) (c : I → ℕ) (O : I → Set Cov) (ρ : ∀ i, Cov → RealChartSpace (c i)),
      (∀ i, 96*96 < c i ∧ IsOpen (O i) ∧ ContDiffOn ℝ ∞ (ρ i) (O i) ∧
        (∀ y ∈ O i, Function.Surjective (fderiv ℝ (ρ i) y)) ∧
        (∀ t : ℝ, t ≠ 0 → ∀ y, t • y ∈ O i ↔ y ∈ O i) ∧
        ∀ t : ℝ, t ≠ 0 → ∀ y, ρ i (t • y)=ρ i y) ∧
      ∀ x, x ≠ 0 → finrank ℝ (A₀ x).ker=96 →
        Function.Surjective ((rankQNormalBlock (A₀ x)).comp ((A₀).comp P.subtypeL)) →
        allPairsCubicFailure W₀ C₀ x β mask → ∃ i, x ∈ O i ∧ ρ i x=0 := by
  have hdim := (a.groupKernel.finrank_eq.trans hsq).symm
  exact cubic_failure_cone_finite_atlas A₀ P W₀ C₀ β mask hdim hsq
    (fun x => (installedGroupRightEquiv a x).finrank_eq) (installed_normal_iff_intrinsic_schur a P) hwitness

end Installed

end CriticalEmbedding.SignedPencils.P03
