import CriticalEmbedding.Coefficients.OriginalNormalProductComparison
import CriticalEmbedding.Coefficients.SignedNormalSimplexChains

/-!
# A common original carrier for finitely many marked normal coordinates

Shrink each actual residual rectangle inside one prescribed target rectangle.
The intersection of their interiors is an open neighborhood of the original
parameter. On its discriminant all tangent coordinates are genuine continuous
maps into the indicated base balls. The local signed Thom operators land in
one relative complex and their comparisons satisfy the triangle identity
strictly on chains.
-/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

namespace CriticalEmbedding.Coefficients.FiniteNormalChainCarriers

open CategoryTheory CategoryTheory.Limits Set Function Filter
open SingularChainComparison NormalChains NormalDisk LocalRelativeHomology
open SignedSingular IntegralOrientationCover SignedNormalChainComparison
open ResidualHomologyPatch ResidualPatchOrientation ResidualChartTransition FlagStarRows.ClosedIncidence
open OriginalNormalProductComparison
open scoped Classical Topology

section Signs

variable {X : TopCat.{0}} {τ : X ⟶ X} {c : ℕ} {P : TopPair.{0}} {I : Type*}
  {A : I → Operator τ c P} {target : Operator τ c P}
  (legs : ∀ i,Comparison (A i) target)

def between (i j : I) : Comparison (A i) (A j) where
  hom k := (legs i).hom k-(legs j).hom k
  at_zero := by
    intro x
    simp only [LinearMap.sub_apply]
    rw [map_sub,(legs i).at_zero,(legs j).at_zero]
    abel
  at_succ := by
    intro k x
    simp only [LinearMap.sub_apply]
    rw [map_sub,(legs i).at_succ,(legs j).at_succ]
    abel

theorem triangle (i j l : I) (k : ℕ) (u : ChainGroup τ k) :
    (between legs i j).hom k u+(between legs j l).hom k u=(between legs i l).hom k u := by
  simp only [between, LinearMap.sub_apply]
  abel

end Signs

section RestrictedCover

open SignedNormalCharts
variable {B : TopCat.{0}} {J₀ : Type} {L : B → Type} [∀ b,AddCommGroup (L b)]
  (T : IntegralOrientationCover.Atlas («ι» := J₀) L) (j₀ : J₀)

private def coverProjection : Sheets T j₀ ⟶ B :=
  base T j₀ ≫ TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

private theorem cover_square : deck T j₀ ≫ deck T j₀=𝟙 (Sheets T j₀) := by
  apply TopCat.ext
  intro v
  exact Subtype.ext (T.deck_square v.val)

private theorem cover_free (v : Sheets T j₀) : deck T j₀ v≠v :=
  fun eq => T.deck_free v.val (congrArg Subtype.val eq)

end RestrictedCover

variable {P Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {I : Type*} [Fintype I] (Y : I → Type)
  [∀ i,NormedAddCommGroup (Y i)] [∀ i,NormedSpace ℝ (Y i)] [∀ i,FiniteDimensional ℝ (Y i)]
  {F : (i : I) → P → Y i} {K : P → Z} {a : P} {O : I → Set P} {V : Set P}
  (H : ∀ i,ResidualCoordinates (F i) a (O i)) (J : ResidualCoordinates K a V) (U : Set P)
  (good : ∀ i p,p∈(H i).chart.source → (p∈U ↔ ((H i).chart p).2≠0))
  (other : ∀ p∈J.chart.source,p∈U ↔ (J.chart p).2≠0)
  (c : ℕ) (pos : 0<c) (dims : ∀ i,Module.finrank ℝ (Y i)=c) (dim : Module.finrank ℝ Z=c)
  {t u : ℝ} (ht : 0<t) (hu : 0<u) (targetBox : Box J t u)
  (h : Group (normalPair Z) c)

local notation "Target" => originalPair J U t u
local notation "TargetBase" => TopCat.of (Base (F := K) (a := a) t)
local notation:max "D" i:arg => normalEquiv (H i) J (same_actual (H i) J U (good i) other)

def sourceClass (i : I) : Group (normalPair (Y i)) c :=
  ((integral c).mapIso (normalLinearIso (D i))).inv h

theorem sourceClass_read (i : I) :
    (integral c).map (normalLinear (D i)) (sourceClass Y H J U good other c h i)=h :=
  congrArg (fun m : Group (normalPair Z) c ⟶ Group (normalPair Z) c => m h)
    (((integral c).mapIso (normalLinearIso (D i))).inv_hom_id)

local notation:max "h₀" i:arg => sourceClass Y H J U good other c h i

structure Rectangle (i : I) where
  s : ℝ
  r : ℝ
  s_pos : 0<s
  r_pos : 0<r
  box : Box (H i) s r
  into : patch (H i) s r⊆patch J t u
  agreement : ∀ (X : TopCat.{0}) (τ : X ⟶ X) (square : τ ≫ τ=𝟙 X) (free : ∀ x,τ x≠x)
    (χ : C(X,Sheet)) (opp : ∀ x,χ (τ x)=flip (χ x))
    (p : X ⟶ TopCat.of (Base (F := F i) (a := a) s)) (q : X ⟶ TargetBase)
    (pfix : ∀ x,p (τ x)=p x) (qfix : ∀ x,q (τ x)=q x),
    Nonempty (Comparison (move (overlapMap (H i) J U into)
      (original (H i) U (good i) τ p χ pfix opp c pos (dims i) (h₀ i) r_pos box))
      (original J U other τ q χ qfix opp c pos dim h hu targetBox))

include ht in
theorem rectangles (N : Set P) (atN : N∈𝓝 a) (i : I) :
    ∃ b : Rectangle Y H J U good other c pos dims dim hu targetBox h i,patch (H i) b.s b.r⊆N := by
  obtain ⟨s,r,hs,hr,box,sub,inside,all⟩ :=
    cofinal_overlap (H i) J U (good i) other ht hu targetBox N atN
  refine ⟨⟨s,r,hs,hr,box,sub,?_⟩,inside⟩
  intro X τ square free χ opp p q pf qf
  let A := original (H i) U (good i) τ p χ pf opp c pos (dims i) (h₀ i) hr box
  let B := original J U other τ q χ qf opp c pos dim h hu targetBox
  let j := overlapMap (H i) J U sub
  refine ⟨on_rectangle J U other c pos dim t u ht hu targetBox square free (move j A) B ?_⟩
  intro σ
  rw [move_vertex]
  have equal := congrArg (fun m : Group (originalPair (H i) U s r) c ⟶ Group (normalPair Z) c =>
    m (classOf _ c (atVertex A σ))) (all c)
  change (fullIso J U other t u ht hu targetBox c).hom ((integral c).map j (classOf _ c (atVertex A σ)))=
    (integral c).map (normalLinear (D i)) ((fullIso (H i) U (good i) s r hs hr box c).hom (classOf _ c (atVertex A σ))) at equal
  rw [equal,fullIso_hom,fullIso_hom,read_vertex (H i) U (good i) τ p χ pf opp c pos (dims i) (h₀ i) hr box,
    map_zsmul,sourceClass_read Y H J U good other c h i]
  exact (read_vertex J U other τ q χ qf opp c pos dim h hu targetBox σ).symm

variable (N : Set P) (atN : N∈𝓝 a)

local notation:max "chooseRect" i:arg => Exists.choose (rectangles Y H J U good other c pos dims dim ht hu targetBox h N atN i)

/-- A single open original neighborhood lies in every actual carrier,
also for the empty family of input charts. -/
def common : Set P :=
  interior N ∩ (interior (patch J t u) ∩ ⋂ i : I,interior (patch (H i) (chooseRect i).s (chooseRect i).r))

theorem common_open : IsOpen (common Y H J U good other c pos dims dim ht hu targetBox h N atN) :=
  isOpen_interior.inter (isOpen_interior.inter (isOpen_iInter_of_finite fun _ => isOpen_interior))

theorem center_common : a∈common Y H J U good other c pos dims dim ht hu targetBox h N atN := by
  refine ⟨mem_interior_iff_mem_nhds.mpr atN,mem_interior_iff_mem_nhds.mpr (patch_nhds J ht hu),mem_iInter.mpr ?_⟩
  intro i
  exact mem_interior_iff_mem_nhds.mpr (patch_nhds (H i) (chooseRect i).s_pos (chooseRect i).r_pos)

local notation "W" => common Y H J U good other c pos dims dim ht hu targetBox h N atN

theorem common_into (i : I) : W⊆patch (H i) (chooseRect i).s (chooseRect i).r :=
  fun _ hw => interior_subset (mem_iInter.mp hw.2.2 i)

theorem common_target : W⊆patch J t u := fun _ hw => interior_subset hw.2.1

local notation "BaseDisc" => TopCat.of {p : P // p∈W ∧ p∉U}

private def firstCoordinate {A B C₁ E₁ : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C₁] [TopologicalSpace E₁] (e : A ≃ₜ B × C₁) (f : C(E₁,A)) :
    C(E₁,B) :=
  ⟨fun x ↦ (e (f x)).1, continuous_fst.comp (e.continuous.comp f.continuous)⟩

def sourceBase (i : I) : BaseDisc ⟶ TopCat.of (Base (F := F i) (a := a) (chooseRect i).s) := by
  let b := chooseRect i
  have small := common_into Y H J U good other c pos dims dim ht hu targetBox h N atN i
  let incl : C(BaseDisc,patch (H i) b.s b.r) :=
    ⟨fun p => ⟨p.val,small p.property.1⟩,continuous_subtype_val.subtype_mk (fun p₀ : BaseDisc => small p₀.property.1)⟩
  exact TopCat.ofHom (firstCoordinate (productCoordinates (H i) b.s b.r b.box) incl)

def targetBase : BaseDisc ⟶ TargetBase := by
  have small := common_target Y H J U good other c pos dims dim ht hu targetBox h N atN
  let incl : C(BaseDisc,patch J t u) :=
    ⟨fun p => ⟨p.val,small p.property.1⟩,continuous_subtype_val.subtype_mk (fun p₀ : BaseDisc => small p₀.property.1)⟩
  exact TopCat.ofHom (firstCoordinate (productCoordinates J t u targetBox) incl)

local notation:max "p" i:arg => sourceBase Y H J U good other c pos dims dim ht hu targetBox h N atN i
local notation "q" => targetBase Y H J U good other c pos dims dim ht hu targetBox h N atN

variable {X : TopCat.{0}} (τ : X ⟶ X) (sq : τ ≫ τ=𝟙 X) (free : ∀ x : X,τ x≠x)
  (χ : C(X,Sheet)) (opp : ∀ x,χ (τ x)=flip (χ x))
  («π» : X ⟶ (TopCat.of {p₀ : P // p₀∈(common Y H J U good other c pos dims dim ht hu targetBox h N atN) ∧ p₀∉U})) (fix : ∀ x,«π» (τ x)=«π» x)

def actualLeg (i : I) := (chooseRect i).agreement X τ sq free χ opp («π» ≫ p i) («π» ≫ q)
  (fun x => congrArg (p i) (fix x)) (fun x => congrArg (q) (fix x)) |>.some

/-- The local operators use the original coordinates of the same
discriminant point. The face comparison is integer linear, strictly
transitive on triples and antisymmetric on the two orientation lifts. -/
theorem actual_triangle (i j l : I) (k : ℕ) (z : ChainGroup τ k) :
    let legs := actualLeg Y H J U good other c pos dims dim ht hu targetBox h N atN τ sq free χ opp «π» fix
    (between legs i j).hom k z+(between legs j l).hom k z=(between legs i l).hom k z := by
  intro legs
  exact triangle legs i j l k z

section Cover

open SignedNormalCharts

variable {J₀ : Type} {L : (TopCat.of {p₀ : P // p₀∈(common Y H J U good other c pos dims dim ht hu targetBox h N atN) ∧ p₀∉U}) → Type} [∀ b,AddCommGroup (L b)]
  (T : IntegralOrientationCover.Atlas («ι» := J₀) L) (j₀ : J₀)

def chartLegs := actualLeg Y H J U good other c pos dims dim ht hu targetBox h N atN
  (deck T j₀) (cover_square T j₀) (cover_free T j₀) (sign T j₀) (flip_chart T j₀)
  (coverProjection T j₀) (fun _ => rfl)

theorem signed_triangle (i j l : I) (k : ℕ) (z : ChainGroup (deck T j₀) k) :
    let legs := chartLegs Y H J U good other c pos dims dim ht hu targetBox h N atN T j₀
    (between legs i j).hom k z+(between legs j l).hom k z=(between legs i l).hom k z := by
  intro legs
  exact triangle legs i j l k z

end Cover

#print axioms center_common
#print axioms actual_triangle
#print axioms signed_triangle

end CriticalEmbedding.Coefficients.FiniteNormalChainCarriers
