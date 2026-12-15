import CriticalEmbedding.Convergence.PhysicalAppendedCompressedTube
import CriticalEmbedding.Convergence.PhysicalMaterialPhaseCollars

/-! Widen only the extension used to read an actual fresh atom.  The selected
position, its two real fields, the clock and the joint point stay fixed. -/
noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Installation Correction.Phase1 Correction.IntegerCarriers
open Convergence Convergence.Smoothing Convergence.FreshRegister MeasureTheory
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 8000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M L : Type*} [Fintype L] [DecidableEq L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "Row" => Key →₀ ℤ
open Metric
open CriticalEmbedding.NewBatch09

private theorem buffered_compact_chart
    (ob own:OpenPartialHomeomorph M X)
    (ho:ob∈maximalAtlas 𝓘(ℝ, X) ∞ M) (hs:own∈maximalAtlas 𝓘(ℝ, X) ∞ M)
    (O S₀:Set M) (co:IsCompact O) (cs:IsCompact S₀) (io:O⊆ob.source) (isrc:S₀⊆own.source) :
    ∃δ>0,∃A:ℝ,1≤A ∧ ∀p∈S₀,∀x∈O,∀y∈ob.source,p∈ob.source →
      dist (ob x) (ob p)≤δ → dist (ob y) (ob p)≤δ →
      y∈own.source ∧ dist (own y) (own p)≤A*dist (ob y) (ob p) := by
  let V:=ob '' O
  have vc:IsCompact V:=co.image_of_continuousOn (ob.continuousOn.mono io)
  have vi:V⊆ob.target:=by rintro _ ⟨x,hx,rfl⟩;exact ob.map_source (io hx)
  obtain ⟨u,up,uIn⟩:=vc.exists_cthickening_subset_open ob.open_target vi
  let W:=Metric.cthickening u V
  have wc:IsCompact W:=vc.cthickening
  let foot:=ob.symm '' W
  have fc:IsCompact foot:=wc.image_of_continuousOn (ob.symm.continuousOn.mono uIn)
  have fi:foot⊆ob.source:=by rintro _ ⟨z,hz,rfl⟩;exact ob.map_target (uIn hz)
  let overlap:=ob '' (S₀∩foot)
  have k:IsCompact overlap:=(cs.inter_right fc.isClosed).image_of_continuousOn
    (ob.continuousOn.mono (inter_subset_right.trans fi))
  let Ω:=ob.target∩(ob.symm:X→M) ⁻¹' own.source
  have opened:IsOpen Ω:=ob.isOpen_inter_preimage_symm own.open_source
  have contained:overlap⊆Ω:=by
    rintro _ ⟨p,hp,rfl⟩
    have good:=fi hp.2
    refine ⟨ob.map_source good, ?_⟩
    change ob.symm (ob p) ∈ own.source
    rw [ob.left_inv good]
    exact isrc hp.1
  obtain ⟨t,tp,tIn⟩:=k.exists_cthickening_subset_open opened contained
  let tube:=Metric.cthickening t overlap
  have tc:IsCompact tube:=k.cthickening
  let g:X→X:=(own:M→X) ∘ (ob.symm:X→M)
  have smooth:ContDiffOn ℝ ∞ g Ω:=maximalTransition_contDiffOn hs ho
  obtain ⟨C,_,bound⟩:=GlobalEmbedding.Initialization.exists_compact_smooth_derivative_bounds
    tc opened tIn g smooth
  refine ⟨min u t,lt_min up tp,max 1 (C 1),le_max_left _ _,?_⟩
  intro p hp x hx y yobs pobs originClose close
  have pt:ob p∈W:=Metric.mem_cthickening_of_dist_le _ _ _ _ (Set.mem_image_of_mem ob hx)
    (by rw [dist_comm];exact originClose.trans (min_le_left _ _))
  have pfoot:p∈foot:=⟨ob p,pt,ob.left_inv pobs⟩
  have pin:ob p∈overlap:=Set.mem_image_of_mem ob ⟨hp,pfoot⟩
  have ball:Metric.closedBall (ob p) t⊆tube:=
    fun z hz=>Metric.mem_cthickening_of_dist_le _ _ _ _ pin (Metric.mem_closedBall.mp hz)
  have yball:ob y∈Metric.closedBall (ob p) t:=Metric.mem_closedBall.mpr (close.trans (min_le_right _ _))
  have access:ob.symm (ob y)∈own.source:=(tIn (ball yball)).2
  have grad (z:X) (hz:z∈Metric.closedBall (ob p) t) : ‖fderiv ℝ g z‖≤max 1 (C 1):=by
    have h₁:=bound 1 z (ball hz)
    rw [norm_iteratedFDeriv_one] at h₁
    exact h₁.trans (le_max_right _ _)
  have variation:=(convex_closedBall (ob p) t).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz=>(smooth.contDiffAt (opened.mem_nhds (tIn (ball hz)))).differentiableAt (by simp))
    grad (Metric.mem_closedBall_self tp.le) yball
  exact ⟨by simpa only [ob.left_inv yobs] using access,
    by simpa only [dist_eq_norm,g,Function.comp_apply,ob.left_inv yobs,ob.left_inv pobs] using variation⟩

def BufferedAtlasNear (atlas:BufferedScalarAtlas L n M) (windows:L → Set M) (δ A:ℝ) : Prop :=
  ∀(centers:L→X) (s:{v:ℝ//0<v}) (o i:L) (p x y:M),
      let ob:=atlas.nativeCharts centers s o
      let own:=atlas.nativeCharts centers s i
      p∈windows i → x∈windows o → y∈ob.source → p∈ob.source →
      (s:ℝ)*dist (ob x) (ob p)≤δ →
      (s:ℝ)*dist (ob y) (ob p)≤δ →
      y∈own.source ∧ dist (own y) (own p)≤A*dist (ob y) (ob p)

/-- The collar and the comparison constant precede all chart centers and dilations,
all later Gaussian rooms, the lattice mesh, and the angular marks. -/
theorem buffered_chart_near
    (atlas:BufferedScalarAtlas L n M) (windows:L → Set M)
    (closed:∀ i,IsClosed (windows i)) (inside:∀i,windows i⊆(atlas.chart i).source) :
    ∃δ>0,∃A:ℝ,1≤A ∧ BufferedAtlasNear atlas windows δ A := by
  classical
  choose tol htol fee hfee paid using fun (o i:L)=>buffered_compact_chart
    (atlas.chart o) (atlas.chart i) (atlas.smoothChart o) (atlas.smoothChart i)
    (windows o) (windows i) (closed o).isCompact
    (closed i).isCompact (inside o) (inside i)
  have all:∀ᶠ t in 𝓝[>] (0:ℝ),∀o i:L,t<tol o i:=
    eventually_all.mpr (fun o=>eventually_all.mpr (fun i=>(eventually_lt_nhds (htol o i)).filter_mono nhdsWithin_le_nhds))
  have positive:∀ᶠ t in 𝓝[>] (0:ℝ),0<t:=self_mem_nhdsWithin
  obtain ⟨δ,dp,smaller⟩:=(positive.and all).exists
  let A:=1+∑o:L,∑i:L,fee o i
  have nn (o i:L):0≤fee o i:=(by norm_num : (0:ℝ)≤1).trans (hfee o i)
  have pos (o:L):0≤∑i:L,fee o i:=Finset.sum_nonneg fun i _=>nn o i
  have size (o i:L):fee o i≤A:=by
    have h₁:=Finset.single_le_sum (s:=Finset.univ) (f:=fun j:L=>fee o j) (fun j _=>nn o j) (Finset.mem_univ i)
    have h₂:=Finset.single_le_sum (s:=Finset.univ) (f:=fun j:L=>∑k:L,fee j k) (fun j _=>pos j) (Finset.mem_univ o)
    dsimp only [A]; linarith
  refine ⟨δ,dp,A,le_add_of_nonneg_right (Finset.sum_nonneg (fun o _=>pos o)),?_⟩
  intro centers s o i p x y ob own hp hx yobs pobs originClose close
  have resc (j:L) (y:M) : dist (atlas.chart j y) (atlas.chart j p)=
      (s:ℝ)*dist (atlas.nativeCharts centers s j y) (atlas.nativeCharts centers s j p):=by
    change dist _ _=(s:ℝ)*dist ((s:ℝ)⁻¹ • (atlas.chart j y-centers j)) ((s:ℝ)⁻¹ • (atlas.chart j p-centers j))
    have subEq:(atlas.chart j y-centers j)-(atlas.chart j p-centers j)=atlas.chart j y-atlas.chart j p:=by abel
    rw [dist_eq_norm,dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr s.property),
      subEq,←mul_assoc,mul_inv_cancel₀ s.property.ne',one_mul]
  have closeBase:dist (atlas.chart o y) (atlas.chart o p)≤tol o i:=
    (resc o y).trans_le (close.trans (smaller o i).le)
  have originBase:dist (atlas.chart o x) (atlas.chart o p)≤tol o i:=
    (resc o x).trans_le (originClose.trans (smaller o i).le)
  obtain ⟨good,move⟩:=paid o i p hp x hx y yobs pobs originBase closeBase
  refine ⟨good,le_of_not_gt (fun bad=>?_ )⟩
  apply not_le_of_gt (mul_lt_mul_of_pos_left bad s.property)
  calc
    (s:ℝ)*dist (own y) (own p)=dist (atlas.chart i y) (atlas.chart i p):=(resc i y).symm
    _≤fee o i*dist (atlas.chart o y) (atlas.chart o p):=move
    _≤A*((s:ℝ)*dist (ob y) (ob p)):=by rw [←resc o y]; exact mul_le_mul_of_nonneg_right (size o i) dist_nonneg
    _=(s:ℝ)*(A*dist (ob y) (ob p)):=by ring

section Letters
variable {base : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}
variable (P : MaterialPhaseCollar base.atlas base.window)

/-- We need no consistency condition on two independently chosen
cutoffs: the preselected collar carries a single affine scalar. -/
abbrev widenedLetter (T : FixedGaussianMaterial base) : M → ℝ :=
  T.collaredPhase P

theorem widened_unchanged (T : FixedGaussianMaterial base) :
    (∀ y ∈ T.body, T.extension.phase ∘ (T.chart.symm : X → M) =ᶠ[𝓝 y]
      widenedLetter P T ∘ (T.chart.symm : X → M)) ∧
    ∀ x ∈ tsupport (T.onManifold T.nativeReal) ∪ tsupport (T.onManifold T.nativeImag),
      Complex.exp (Complex.I*((T.extension.phase x/(T.width:ℝ)^2:ℝ):ℂ)) =
      Complex.exp (Complex.I*((widenedLetter P T x/(T.width:ℝ)^2:ℝ):ℂ)) := by
  exact ⟨fun y hy => T.collared_phase_germ P y hy,fun x hx => T.collared_carrier_on_support P x hx⟩

theorem widened_germ (T : FixedGaussianMaterial base) (o : L) (z : X)
    (target : z ∈ (base.chart o).target) (hit : (base.chart o).symm z ∈ base.window T.source) :
    widenedLetter P T ∘ ((base.chart o).symm : X → M) =ᶠ[𝓝 z]
      materialAffinePhase base.atlas base.center base.scale T.source T.frequency
        (-(T.frequency T.center)) ∘ ((base.chart o).symm : X → M) :=
  P.affine_germ base.center base.scale T.source o T.frequency (-(T.frequency T.center)) z target
    (interior_subset (P.protects T.source hit))

/-- The original support can be smaller than a whole physical room;
the affine identity on the room follows from the *purchased window*
and not from an assertion about the original support. -/
theorem widened_motion (T : FixedGaussianMaterial base) (o : L) (x₀ : X)
    (wb : Pos) (wide : T.chart.symm '' closedBall x₀ (16*(wb:ℝ)) ⊆ base.window T.source)
    {δ A : ℝ} (move : BufferedAtlasNear base.atlas base.window δ A)
    (p x : M) (hp : p ∈ base.window T.source) (hx : x ∈ base.window o)
    (pobs : p ∈ (base.chart o).source) (start : dist (T.chart p) x₀ ≤ 4*(wb:ℝ))
    (originNear : (base.scale:ℝ)*dist (base.chart o x) (base.chart o p) ≤ δ)
    (z : X) (target : z ∈ (base.chart o).target)
    (close : (base.scale:ℝ)*dist z (base.chart o p) ≤ δ)
    (radius : A*dist z (base.chart o p) ≤ 12*(wb:ℝ)) :
    let y := (base.chart o).symm z
    y ∈ T.chart.source ∧ T.chart y ∈ closedBall x₀ (16*(wb:ℝ)) ∧
    widenedLetter P T ∘ ((base.chart o).symm : X → M) =ᶠ[𝓝 z]
      materialAffinePhase base.atlas base.center base.scale T.source T.frequency
        (-(T.frequency T.center)) ∘ ((base.chart o).symm : X → M) := by
  intro y
  have idy : base.chart o y = z := (base.chart o).right_inv target
  obtain ⟨owner,nearby⟩ := move base.center base.scale o T.source p x y hp hx
    ((base.chart o).map_target target) pobs originNear
    (show (base.scale:ℝ)*dist (base.chart o y) (base.chart o p) ≤ δ by rw [idy];exact close)
  have upper : dist (T.chart y) (T.chart p) ≤ A*dist z (base.chart o p) := by
    rw [← idy]
    exact nearby
  have ball : T.chart y ∈ closedBall x₀ (16*(wb:ℝ)) := by
    exact mem_closedBall.mpr ((dist_triangle _ (T.chart p) _).trans
      ((add_le_add (upper.trans radius) start).trans_eq (by ring)))
  exact ⟨owner,ball,widened_germ P T o z target
    (wide ⟨T.chart y,ball,T.chart.left_inv owner⟩)⟩

variable {I₁ : Type*} [Fintype I₁] {angle : I₁ → Type*} [∀ i, MeasurableSpace (angle i)]
    {law₁ : ∀ i, Measure (angle i)} {points : I₁ → ℕ}
    (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law₁ i))
    (Z : ∀ i : I₁, Fin (points i) → angle i → FixedGaussianMaterial
      (show MixedPhysicalSite (ℕ ⊕ ℕ) L n M from base))
    (α : ∀ i, Fin (points i) → ℝ) (d : ℝ) (other : Key → M → ℝ) (later : Key → ℝ)

/-- The original U,V,Z addresses are untouched.  The selected register's
right addresses use the very same Fin, source and squared clock. -/
def bufferedRegisterPhase : Key → M → ℝ
  | .inl i => other (.inl i)
  | .inr i => if hi : i < Fintype.card (selectedSiteLayout atoms)
      then widenedLetter P (selectedSiteMaterial atoms Z α ⟨i,hi⟩) else other (.inr i)

def bufferedRegisterWave : Key → ℝ
  | .inl i => later (.inl i)
  | .inr i => if i < Fintype.card (selectedSiteLayout atoms) then d^2 else later (.inr i)

local notation "Live" => base.withMaterialPhases (bufferedRegisterPhase P atoms Z α other)
    (bufferedRegisterWave atoms d later)
theorem buffered_register_observer (a : Fin (Fintype.card (selectedSiteLayout atoms))) (o : L) :
    let T := selectedSiteMaterial atoms Z α a
    (∀ i : ℕ,(Live).phase o (.inl i) = other (.inl i) ∘ ((base.chart o).symm : X → M) ∧
      (Live).wavelength o (.inl i) = later (.inl i)) ∧
    (Live).phase o (.inr a.val) = widenedLetter P T ∘ ((base.chart o).symm : X → M) ∧
    (Live).wavelength o (.inr a.val) = d^2 ∧
    ∀ y ∈ T.body, T.extension.phase ∘ (T.chart.symm : X → M) =ᶠ[𝓝 y]
      (Live).phase T.source (.inr a.val) := by
  intro T
  have ph : bufferedRegisterPhase P atoms Z α other (.inr a.val) = widenedLetter P T :=
    dif_pos a.isLt
  refine ⟨fun i => ⟨rfl,rfl⟩,?_,if_pos a.isLt,?_⟩
  · exact congrArg (fun f => f ∘ ((base.chart o).symm : X → M)) ph
  · intro y hy
    change _ =ᶠ[𝓝 y] bufferedRegisterPhase P atoms Z α other (.inr a.val) ∘ (T.chart.symm : X → M)
    rw [ph]
    exact (widened_unchanged P T).1 y hy

/-- Actual selected address, one witness for that label anywhere in
the cell, then the same affine germ at all points of the cell. -/
theorem buffered_register_ball (slot : Fin (Fintype.card (selectedSiteLayout atoms)))
    (o : L) (x₀ center : X) (wb : Pos) (r : ℝ) {δ A : ℝ}
    (apos : 1 ≤ A) (move : BufferedAtlasNear base.atlas base.window δ A)
    (small : (base.scale:ℝ)*(2*r) ≤ δ) (fitted : A*(2*r) ≤ 12*(wb:ℝ))
    (inside : closedBall center r ⊆ (base.chart o).target) :
    let T := selectedSiteMaterial atoms Z α slot
    T.chart.symm '' closedBall x₀ (16*(wb:ℝ)) ⊆ base.window T.source →
    ∀ p x : M, p ∈ T.chart.symm '' T.body → x ∈ base.window o →
      p ∈ (base.chart o).source → base.chart o p ∈ closedBall center r →
      base.chart o x ∈ closedBall center r → dist (T.chart p) x₀ ≤ 4*(wb:ℝ) →
    (Live).wavelength o (.inr slot.val) = d^2 ∧
    ∀ z ∈ closedBall center r,
      let y := (base.chart o).symm z
      y ∈ T.chart.source ∧ T.chart y ∈ closedBall x₀ (16*(wb:ℝ)) ∧
      (Live).phase o (.inr slot.val) =ᶠ[𝓝 z]
        materialAffinePhase base.atlas base.center base.scale T.source T.frequency
          (-(T.frequency T.center)) ∘ ((base.chart o).symm : X → M) := by
  intro T wide p x inBody hx pobs pin xin start
  have diam (y : X) (hy : y ∈ closedBall center r) : dist y (base.chart o p) ≤ 2*r := by
    have hp := mem_closedBall.mp pin
    have h := mem_closedBall.mp hy
    exact (dist_triangle_right y (base.chart o p) center).trans ((add_le_add h hp).trans_eq (two_mul _).symm)
  have close (y : X) (hy : y ∈ closedBall center r) :
      (base.scale:ℝ)*dist y (base.chart o p) ≤ δ :=
    (mul_le_mul_of_nonneg_left (diam y hy) base.scale.2.le).trans small
  have actual := buffered_register_observer P atoms Z α d other later slot o
  refine ⟨actual.2.2.1,?_⟩
  intro z hz
  rw [actual.2.1]
  exact widened_motion P T o x₀ wb wide move p x (T.window inBody) hx pobs start
    (close _ xin) z (inside hz) (close z hz)
    ((mul_le_mul_of_nonneg_left (diam z hz) (zero_le_one.trans apos)).trans fitted)

#print axioms buffered_chart_near
#print axioms widened_unchanged
#print axioms widened_germ
#print axioms widened_motion
#print axioms buffered_register_observer
#print axioms buffered_register_ball
end Letters
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
