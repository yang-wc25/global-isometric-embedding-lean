import CriticalEmbedding.Feedback.FirstHermitePosition
import CriticalEmbedding.Feedback.ActualVisitComparison

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped Classical ContDiff Topology BigOperators NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]
open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "Key" => (ℕ ⊕ ℕ)
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M

open GlobalEmbedding.Upgrade GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open Installation.PolarGap Metric Installation.NativeAccelerationJets GlobalEmbedding.Paper.SymmetricSquareNorms
set_option maxHeartbeats 50000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 31000
variable [DecidableEq L]

variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h := h) (Hh := H (owner x)) site (owner x) tensor metric
      (laws (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)

section RegisteredFirstDrawGram
open Endpoint.PrimaryGaussianTransport GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
set_option maxHeartbeats 44000000
set_option synthInstance.maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false

/-- The common fast phase may be differentiated once before rotation.
D is the derivative of the radial amplitude, E the phase derivative
times that amplitude. The two entries carry opposite quarter turns. -/
private theorem registered_draw_velocity
    (A B : Y) (δ : ℝ) (nz : δ ≠ 0) (ξ : StrongDual ℝ X)
    (z x u : X) (g b : X → ℝ)
    (dg : DifferentiableAt ℝ g x) (db : DifferentiableAt ℝ b x) :
    let t := fun y => ξ (y-z)/δ + b y
    let a := fun y => δ*g y*Real.cos (t y)
    let c := fun y => δ*g y*Real.sin (t y)
    let re := fun y => a y • A - c y • B
    let im := fun y => c y • A + a y • B
    let D := δ*fderiv ℝ g x u
    let E := g x*(ξ u + δ*fderiv ℝ b x u)
    let p := D*Real.cos (t x) - E*Real.sin (t x)
    let q := D*Real.sin (t x) + E*Real.cos (t x)
    fderiv ℝ re x u = p • A - q • B ∧ fderiv ℝ im x u = q • A + p • B := by
  intro t a c re im D E p q
  have dt : HasFDerivAt t (δ⁻¹ • ξ + fderiv ℝ b x) x := by
    have affine : HasFDerivAt (fun v => ξ (v-z)/δ) (δ⁻¹ • ξ) x := by
      simpa [div_eq_inv_mul,Function.comp_def] using
        (ξ.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z)).const_mul δ⁻¹
    exact affine.add db.hasFDerivAt
  have da := (dg.hasFDerivAt.const_mul δ).mul dt.cos
  have dc := (dg.hasFDerivAt.const_mul δ).mul dt.sin
  have row : fderiv ℝ a x u = p ∧ fderiv ℝ c x u = q := by
    dsimp only [a,c,p,q,D,E]
    rw [da.fderiv,dc.fderiv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply,smul_eq_mul]
    constructor <;> field_simp [nz] <;> ring
  have ra : DifferentiableAt ℝ a x := da.differentiableAt
  have rc : DifferentiableAt ℝ c x := dc.differentiableAt
  have left := (ra.hasFDerivAt.smul_const A).sub (rc.hasFDerivAt.smul_const B)
  have right := (rc.hasFDerivAt.smul_const A).add (ra.hasFDerivAt.smul_const B)
  rw [show fderiv ℝ re x = _ from left.fderiv,show fderiv ℝ im x = _ from right.fderiv]
  constructor <;> simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smulRight_apply,row.1,row.2]

private theorem registered_draw_rotate (A B : Y) (D E F G t : ℝ) :
    let p := D*Real.cos t - E*Real.sin t
    let q := D*Real.sin t + E*Real.cos t
    let r := F*Real.cos t - G*Real.sin t
    let s := F*Real.sin t + G*Real.cos t
    (1/2:ℝ)*(inner ℝ (p • A - q • B) (r • A - s • B) +
      inner ℝ (q • A + p • B) (s • A + r • B)) =
      (1/2:ℝ)*(‖A‖^2 + ‖B‖^2)*(D*F + E*G) := by
  intro p q r s
  have trig : p*r + q*s = D*F + E*G := by
    dsimp only [p,q,r,s]
    linear_combination (D*F + E*G) * Real.cos_sq_add_sin_sq t
  rw [← trig]
  simp only [inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
  rw [real_inner_comm B A]
  ring

variable {F₀ : M → Y} {ob : OpenPartialHomeomorph M X} {σ₀ : ℝ}
  (N₀ : NormalMeanChart S h F₀ ob σ₀)
  {m : PolynomialMark (Fin 1) n (criticalDim n)} {ξ : StrongDual ℝ X}
  {z : X} {w : Pos} {gate : X → ℝ}
  {β : Fin 2 → StrongDual ℝ X} {A : SchwartzMap X ℂ}
  {a b : SchwartzMap X (StrongDual ℝ X)}

/-- Both factors use the selected first draw. The masks may differ.
Taking them equal gives the half-sum of the two real self Grams.
The identity is ordered in the masks and the directions. Neither
orthogonality of the two ground vectors nor division by a mask is used. -/
theorem registered_draw_ordered_gram_of_frequency
    (hz : z ∈ N₀.domain) (reg : ContDiffAt ℝ ∞ (F₀ ∘ (ob.symm : X → M)) z)
    (freq : m.frequency = ξ) (β : Fin 2 → StrongDual ℝ X)
    (amp : ℝ) (f g : X → ℝ) (x u v : X)
    (df : DifferentiableAt ℝ f x) (dg : DifferentiableAt ℝ g x) :
    let r := registeredGroundCarrier m (fun _ => 1) 0 w z false
    let t := registeredGroundCarrier m (fun _ => 1) 0 w z true
    let fast := fun p q y =>
      registeredSymbolLift N₀ z z (registeredSymbolFast N₀.stress ξ β p q y)
    let re := fun (s : X → ℝ) (y : X) => amp • (s y • fast r t y)
    let im := fun (s : X → ℝ) (y : X) => amp • (s y • fast t (-r) y)
    let N := fun j => N₀.groundVector z ξ (β j)
    let y := GaussianPrimary.offset z w
    let env := fun (s : X → ℝ) (p : X) => s p * Real.exp (-(m.damping (y p) (y p))/2)
    let chirp := fun p => m.chirp (y p) (y p)/2
    let ω := fun l => ξ l + (w:ℝ)^2*fderiv ℝ chirp x l
    (1/2:ℝ)*(inner ℝ (fderiv ℝ (re f) x u) (fderiv ℝ (re g) x v) +
      inner ℝ (fderiv ℝ (im f) x u) (fderiv ℝ (im g) x v)) =
      amp^2 * ((‖N 0‖^2+‖N 1‖^2)/2) *
        ((w:ℝ)^4*fderiv ℝ (env f) x u*fderiv ℝ (env g) x v +
          env f x*env g x*ω u*ω v) := by
  intro r t fast re im N y env chirp ω
  let δ := (w:ℝ)^2
  let θ := fun p => ξ (p-z)/δ + chirp p
  have sy : ContDiff ℝ ∞ y := (contDiff_id.sub contDiff_const).const_smul _
  have de := ((((m.damping.contDiff.comp sy).clm_apply sy).neg.div_const 2).exp).differentiable
    (by simp) x
  have db : DifferentiableAt ℝ chirp x :=
    (((m.chirp.contDiff.comp sy).clm_apply sy).div_const 2).differentiable (by simp) x
  have polar (p q : X → ℝ) (j : X) :
      fast p q j = p j • N 0 - q j • N 1 :=
    registered_symbol_ground N₀ z hz reg ξ β p q j
  have velocity (s : X → ℝ) (ds : DifferentiableAt ℝ s x) (l : X) :
      let D := δ*(amp*fderiv ℝ (env s) x l)
      let E := (amp*env s x)*ω l
      let p := D*Real.cos (θ x) - E*Real.sin (θ x)
      let q := D*Real.sin (θ x) + E*Real.cos (θ x)
      fderiv ℝ (re s) x l = p • N 0 - q • N 1 ∧
        fderiv ℝ (im s) x l = q • N 0 + p • N 1 := by
    intro D E p q
    let h₁ := fun j => amp * env s j
    let C := fun j => δ*h₁ j*Real.cos (θ j)
    let S₁ := fun j => δ*h₁ j*Real.sin (θ j)
    have ds₁ : DifferentiableAt ℝ (env s) x := ds.mul de
    have dh : HasFDerivAt h₁ (amp • fderiv ℝ (env s) x) x :=
      ds₁.hasFDerivAt.const_mul amp
    have fc (j : X) : C j = amp*(s j*r j) := by
      simp only [C,h₁,env,r,registeredGroundCarrier,Bool.false_eq_true,if_false,freq,
        θ,chirp,δ,y]
      ring
    have fs (j : X) : S₁ j = amp*(s j*t j) := by
      simp only [S₁,h₁,env,t,registeredGroundCarrier,if_true,freq,θ,chirp,δ,y]
      ring
    have left : re s = fun j => C j • N 0 - S₁ j • N 1 := by
      funext j
      dsimp only [re]
      rw [polar,fc,fs]
      simp only [smul_sub,smul_smul,mul_assoc]
    have right : im s = fun j => S₁ j • N 0 + C j • N 1 := by
      funext j
      dsimp only [im]
      rw [polar,fc,fs,Pi.neg_apply,neg_smul,sub_neg_eq_add]
      simp only [smul_add,smul_smul,mul_assoc]
    rw [left,right]
    have vel := registered_draw_velocity (N 0) (N 1) δ (pow_ne_zero 2 w.property.ne')
      ξ z x l h₁ chirp dh.differentiableAt db
    have diff : fderiv ℝ h₁ x l = amp*fderiv ℝ (env s) x l := by
      rw [dh.fderiv,ContinuousLinearMap.smul_apply,smul_eq_mul]
    dsimp only [D,E,p,q]
    rw [← diff]
    exact vel
  obtain ⟨fr,fi⟩ := velocity f df u
  obtain ⟨gr,gi⟩ := velocity g dg v
  rw [fr,fi,gr,gi]
  refine (registered_draw_rotate (N 0) (N 1)
    (δ*(amp*fderiv ℝ (env f) x u)) ((amp*env f x)*ω u)
    (δ*(amp*fderiv ℝ (env g) x v)) ((amp*env g x)*ω v) (θ x)).trans ?_
  dsimp only [δ]
  ring

#print axioms registered_draw_ordered_gram_of_frequency

/-- Exact specialization to the mass of a selected angular occurrence.
In the old principal term f is the column mask, in the first visit it
is the plateau. The right factor may be either mask independently. -/
def RegisteredDrawSampledGram
    (mark : PolynomialMark (Fin 1) n (criticalDim n)) (freq : StrongDual ℝ X)
    (center : X) (width : Pos) (covectors : Fin 2 → StrongDual ℝ X)
    {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    (Q : OriginalAngularAtoms ν) (j : Fin Q.count) (step : Pos)
    (strength : ℝ) : Prop :=
    let jac := ((step:ℝ)/(width:ℝ))^n
    let amp := Real.sqrt jac * Real.sqrt (Q.weight j * strength)
    let r := registeredGroundCarrier mark (fun _ => 1) 0 width center false
    let t := registeredGroundCarrier mark (fun _ => 1) 0 width center true
    let fast := fun p q y =>
      registeredSymbolLift N₀ center center (registeredSymbolFast N₀.stress freq covectors p q y)
    let re := fun (s : X → ℝ) (y : X) => amp • (s y • fast r t y)
    let im := fun (s : X → ℝ) (y : X) => amp • (s y • fast t (-r) y)
    let N := fun k => N₀.groundVector center freq (covectors k)
    let y := GaussianPrimary.offset center width
    let env := fun (s : X → ℝ) (p : X) => s p * Real.exp (-(mark.damping (y p) (y p))/2)
    let chirp := fun p => mark.chirp (y p) (y p)/2
    let ω := fun x l => freq l + (width:ℝ)^2*fderiv ℝ chirp x l
    amp^2 = jac*(Q.weight j*strength) ∧
    (∀ (cut : X → ℝ) (x : X),
      let α := fun p => cut (y p)
      let cr := registeredGroundCarrier mark cut 1 width center false
      let si := registeredGroundCarrier mark cut 1 width center true
      re α x = amp • (cr x • N 0 - si x • N 1) ∧
      im α x = amp • (si x • N 0 - (-cr) x • N 1)) ∧
    ∀ (f g : X → ℝ) (x u v : X), DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
      (1/2:ℝ)*(inner ℝ (fderiv ℝ (re f) x u) (fderiv ℝ (re g) x v) +
        inner ℝ (fderiv ℝ (im f) x u) (fderiv ℝ (im g) x v)) =
        jac*(Q.weight j*strength) * ((‖N 0‖^2+‖N 1‖^2)/2) *
          ((width:ℝ)^4*fderiv ℝ (env f) x u*fderiv ℝ (env g) x v +
            env f x*env g x*ω x u*ω x v)

theorem registered_draw_sampled_gram
    {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    (Q : OriginalAngularAtoms ν) (j : Fin Q.count) (step : Pos)
    (strength : ℝ) (nn : 0 ≤ strength)
    (hz : z ∈ N₀.domain) (reg : ContDiffAt ℝ ∞ (F₀ ∘ (ob.symm : X → M)) z)
    (freq : m.frequency = ξ) (β : Fin 2 → StrongDual ℝ X) :
    RegisteredDrawSampledGram N₀ m ξ z w β Q j step strength := by
  unfold RegisteredDrawSampledGram
  intro jac amp r t fast re im N y env chirp ω
  have sq : amp^2 = jac*(Q.weight j*strength) := by
    have hj : 0 ≤ jac := pow_nonneg (div_nonneg step.property.le w.property.le) n
    dsimp only [amp]
    rw [mul_pow,Real.sq_sqrt hj,
      Real.sq_sqrt (mul_nonneg (Q.positive j).le nn)]
  refine ⟨sq,?_,?_⟩
  · intro cut x α cr si
    have polar (p q : X → ℝ) : fast p q x = p x • N 0 - q x • N 1 :=
      registered_symbol_ground N₀ z hz reg ξ β p q x
    have rc : cr x = α x * r x := by
      simp only [cr,r,registeredGroundCarrier,one_smul,α,y]
      ring
    have ic : si x = α x * t x := by
      simp only [si,t,registeredGroundCarrier,one_smul,α,y]
      ring
    constructor <;> simp only [re,im,polar,Pi.neg_apply,rc,ic] <;> module
  intro f g x u v df dg
  rw [← sq]
  exact registered_draw_ordered_gram_of_frequency (w:=w) N₀ hz reg freq β amp f g x u v df dg

#print axioms registered_draw_sampled_gram
end RegisteredFirstDrawGram


end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
