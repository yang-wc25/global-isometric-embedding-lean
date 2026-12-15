import CriticalEmbedding.Convergence.PhysicalFreshRegister
import CriticalEmbedding.Convergence.PhysicalForcingSourceJets
import CriticalEmbedding.Convergence.PhysicalPrimaryVelocityTables

/-! Actual folded quadratic velocity charge on moving transverse rows;
alias aggregation and both signs live strictly before the estimate. -/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators InnerProductSpace ContDiff Topology Classical

namespace CriticalEmbedding.Convergence.FreshRegister
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing

variable {n : ℕ} {M L : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "FRow" => (Key →₀ ℤ)
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "Pos" => {s : ℝ // 0 < s}

set_option quotPrecheck false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate

local notation "Pair" => Y × Y

def pairPaid (N : ℕ) (ell : Pos) (Ω Z : Set X) (f : X → Pair) (a : ℝ) : Prop :=
  ForcingJet N ell Ω Z (fun y ↦ (f y).1) a ∧ ForcingJet N ell Ω Z (fun y ↦ (f y).2) a

/-- All copies of a given letter may have different envelopes. The
aliases are summed, not discarded by a choice of representative. -/
theorem along_price (site : Site) (T : Weight) (o : L) (j : ℕ)
    (hob : site.chart o ∈ maximalAtlas IM ∞ M)
    (m : FRow) (dbl : m = Finsupp.single (.inr j) 2 ∨ m = -Finsupp.single (.inr j) 2)
    (w : ℝ) (hw : 0 < w) (fast : w ≤ site.wavelength o (.inr j))
    {Ω Z : Set X} (op : IsOpen Ω) (inside : Z ⊆ Ω) (chart : Ω ⊆ (site.chart o).target)
    (reg : ContDiffOn ℝ ∞ (site.phase o (.inr j)) Ω)
    {N : ℕ} {ell : Pos} {a : ℝ}
    (V : X → X) (paid : ForcingJet N ell Ω Z V a)
    (perp : ∀ z ∈ Ω, forcingWordFrequency m (site.phase o) (site.wavelength o) w z (V z) = 0)
    (d : Fin T.weight.count → ℝ) :
    let e : FRow := Finsupp.single (.inr j) 1
    let ob := site.chart o
    let tab := WeightCarrierTable.integer T.weight T.label (site.phase o) (site.wavelength o)
    (∀ i, T.label i = e →
      ∃ P Q : X → Y, ContDiffOn ℝ ∞ P Ω ∧ ContDiffOn ℝ ∞ Q Ω ∧
      ForcingJet N ell Ω Z (fderiv ℝ P) (d i) ∧ ForcingJet N ell Ω Z (fderiv ℝ Q) (d i) ∧
      ∀ y ∈ Ω, ∀ c : Fin (criticalDim n),
        (fun z ↦ (T.weight.realField i (ob.symm z) c:ℂ)+Complex.I*(T.weight.imagField i (ob.symm z) c:ℂ))
          =ᶠ[𝓝 y] fun z ↦ tab.phase i z*integerComplexEnvelope P Q c z) →
    pairPaid N ell Ω Z (fun y ↦ along site T o y (V y) j)
      (∑ i, if T.label i = e then (2:ℝ)^N*d i*a else 0) := by
  intro e ob tab env
  let read := fun i y ↦ if T.label i = e then realVelocityCoefficients tab ob y (V y) (some i) else 0
  let cost := fun i ↦ if T.label i = e then (2:ℝ)^N*d i*a else 0
  have each (i) : pairPaid N ell Ω Z (read i) (cost i) := by
    by_cases hi : T.label i = e
    · obtain ⟨P,Q,hp,hq,rp,rq,placed⟩ := env i hi
      have same : tab.phase i = materialIntegerPhase e (site.phase o) (site.wavelength o) := by
        change materialIntegerPhase (T.label i) _ _ = _
        rw [hi]
      simp only [read,cost,hi,if_true,pairPaid]
      exact FreshTransverse.doubled_velocity_jet tab ob hob i (.inr j) m dbl
        (site.phase o) (site.wavelength o) w hw same fast op inside chart reg P Q hp hq placed
        rp rq V paid perp
    · simp only [read,cost,if_neg hi,pairPaid]
      exact ⟨ForcingJet.zero,ForcingJet.zero⟩
  have left := ForcingJet.sum op inside Finset.univ (fun i y ↦ (read i y).1) cost (fun i _ ↦ (each i).1)
  have right := ForcingJet.sum op inside Finset.univ (fun i y ↦ (read i y).2) cost (fun i _ ↦ (each i).2)
  change pairPaid N ell Ω Z (fun y ↦ ∑ i, read i y) (∑ i, cost i)
  simp only [pairPaid,Prod.fst_sum,Prod.snd_sum]
  exact ⟨left,right⟩

/-- The factor one half in each quadrature neutralises the two inner
products. This price does not contain a leading inverse wavelength. -/
theorem square_charge {N : ℕ} {ell : Pos} {Ω Z : Set X} {a b : ℝ} {P Q : X → Pair}
    (op : IsOpen Ω) (inside : Z ⊆ Ω)
    (hp : pairPaid N ell Ω Z P a) (hq : pairPaid N ell Ω Z Q b) :
    ForcingJet N ell Ω Z (fun y ↦ (squareRead (P y) (Q y)).re) ((2:ℝ)^N*a*b) ∧
      ForcingJet N ell Ω Z (fun y ↦ (squareRead (P y) (Q y)).im) ((2:ℝ)^N*a*b) := by
  let g : Y →L[ℝ] Y →L[ℝ] ℝ := innerSL ℝ
  have short : ‖g‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun y ↦ norm_inner_le_norm x y)
  have v := ForcingJet.sub op inside (ForcingJet.bilinear op inside g short hp.1 hq.1)
    (ForcingJet.bilinear op inside g short hp.2 hq.2)
  have w := ForcingJet.add op inside (ForcingJet.bilinear op inside g short hp.2 hq.1)
    (ForcingJet.bilinear op inside g short hp.1 hq.2)
  have eq : |(1/2:ℝ)| * ((2:ℝ)^N*a*b + (2:ℝ)^N*a*b) = (2:ℝ)^N*a*b := by
    rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    ring
  have re := ForcingJet.neg op inside (ForcingJet.scale op inside (1/2) v)
  have im := ForcingJet.scale op inside (1/2) w
  rw [eq] at re im
  constructor
  · refine ForcingJet.congr op inside re ?_
    intro y _
    change (squareRead (P y) (Q y)).re = -((1/2:ℝ)*
      (inner ℝ (P y).1 (Q y).1 - inner ℝ (P y).2 (Q y).2))
    simp [squareRead,Complex.mul_re] <;> ring
  · refine ForcingJet.congr op inside im ?_
    intro y _
    change (squareRead (P y) (Q y)).im = (1/2:ℝ)*
      (inner ℝ (P y).2 (Q y).1 + inner ℝ (P y).1 (Q y).2)
    simp [squareRead,Complex.mul_im] <;> ring

/-- Native, full fourth input against two moving rows. Both signs are
covered. No mixed or zero slot and no alias is discarded. -/
theorem doubled_charge [Fintype L] (site : Site) (U T R W C : Weight)
    (old : ∀ i j, U.label i (.inr j) = 0)
    (fresh : ∀ i, W.label i = Finsupp.single (.inr i.val) 1)
    (second : Joined T W) (third : Joined R C)
    (uses : site.uses C (site.forcing U W U 1)) (o : L) (j : ℕ) (m : FRow)
    (dbl : m = Finsupp.single (.inr j) 2 ∨ m = -Finsupp.single (.inr j) 2)
    (V V' : X → X) {N : ℕ} {ell : Pos} {Ω Z : Set X} {a b : ℝ}
    (op : IsOpen Ω) (inside : Z ⊆ Ω)
    (hp : pairPaid N ell Ω Z (fun y ↦ along site T o y (V y) j) a)
    (hq : pairPaid N ell Ω Z (fun y ↦ along site T o y (V' y) j) b) :
    let f := fun y ↦ foldedIntegerSource (site.forcing U T R 2 o (V y) (V' y) y) m
    ForcingJet N ell Ω Z (fun y ↦ (f y).re) ((2:ℝ)^N*a*b) ∧
      ForcingJet N ell Ω Z (fun y ↦ (f y).im) ((2:ℝ)^N*a*b) := by
  have h := square_charge op inside hp hq
  have eq := fun y ↦ doubled_reading site U T R W C old fresh second third uses o y (V y) (V' y) j
  rcases dbl with rfl|rfl
  · intro f
    constructor
    · exact ForcingJet.congr op inside h.1 (fun y _ ↦ congrArg Complex.re (eq y).1)
    · exact ForcingJet.congr op inside h.2 (fun y _ ↦ congrArg Complex.im (eq y).1)
  · intro f
    constructor
    · exact ForcingJet.congr op inside h.1 (fun y _ ↦
        (congrArg Complex.re (eq y).2).trans (Complex.conj_re _))
    · exact ForcingJet.congr op inside (ForcingJet.neg op inside h.2) (fun y _ ↦
        (congrArg Complex.im (eq y).2).trans (Complex.conj_im _))


local notation "UnitWidth" => (⟨1,one_pos⟩ : Pos)

/-- Differentiate the native d² envelope: exactly one power of the
spatial scale d is lost, not the whole wavelength. -/
private theorem slow_derivative {N : ℕ} {d : Pos} {Ω Z : Set X} {a C : ℝ} {P : X → Y}
    (op : IsOpen Ω) (p : ForcingJet (N+1) d Ω Z P (|a| *((d:ℝ)^2*C))) :
    ForcingJet N d Ω Z (fderiv ℝ P) ((d:ℝ)*(|a| *C)) := by
  have nonneg : 0 ≤ (d:ℝ)*(|a| *C) := by
    apply le_of_mul_le_mul_left _ d.property
    rw [mul_zero]
    exact p.budget.2.1.trans_eq (by ring)
  refine ForcingJet.derivative op p.smooth nonneg ?_
  intro k hk z hz
  have bound := p.budget.2.2 (k+1) (Nat.succ_le_succ hk) z hz
  apply le_of_mul_le_mul_left _ d.property
  rw [←mul_assoc,←pow_succ']
  exact bound.trans_eq (by ring)

/-- The actual sampled Gaussian fields, not arbitrary symbol fields.
The only loss is d⁻¹ from differentiating the normalised profile.
There is no factor of d⁻² from differentiation of the physical carrier. -/
theorem gaussian_transverse_price {W : QuarticWeight n M} (i : Fin W.count)
    (key : Key) (tab : WeightCarrierTable W) (φ : Key → X → ℝ) (wave : Key → ℝ)
    (sameKey : tab.phase i = materialIntegerPhase (Finsupp.single key 1) φ wave)
    (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
    (N : ℕ) (d : Pos) (lambda : wave key = (d:ℝ)^2)
    (U Q Z : Set X) (openU : IsOpen U) (openQ : IsOpen Q) (inside : Z ⊆ U) (target : U ⊆ e.target)
    (center : X) (ξ : StrongDual ℝ X) (a b : X → Y) (ρ C : ℝ)
    (maps : MapsTo (GaussianPrimary.offset center d) U Q)
    (letter : EqOn (φ key) (GaussianPrimary.phase ξ center) U)
    (realPos : EqOn (W.realField i ∘ (e.symm : X → M)) (ρ • GaussianPrimary.realPosition ξ a b center d) U)
    (imagPos : EqOn (W.imagField i ∘ (e.symm : X → M)) (ρ • GaussianPrimary.imagPosition ξ a b center d) U)
    (realProfile : ForcingJet (N+1) UnitWidth Q (GaussianPrimary.offset center d '' Z)
      (fun y ↦ GaussianPrimary.envelope y • a y) C)
    (imagProfile : ForcingJet (N+1) UnitWidth Q (GaussianPrimary.offset center d '' Z)
      (fun y ↦ GaussianPrimary.envelope y • b y) C)
    (V : X → X) {c : ℝ} (tangent : ∀ x ∈ U, ξ (V x) = 0) (price : ForcingJet N d U Z V c) :
    pairPaid N d U Z (fun y ↦ realVelocityCoefficients tab e y (V y) (some i))
      ((2:ℝ)^N*((d:ℝ)*(|ρ| *C))*c) := by
  let m : FRow := Finsupp.single key 1
  let P := GaussianPrimary.positionAmplitude a center d
  let S := GaussianPrimary.positionAmplitude b center d
  let w := (d:ℝ)^2
  have hw : 0 < w := sq_pos_of_pos d.property
  have support : m.support = {key} := by simp [m]
  have reg := (primary_affine_phase_jet N d U Z openU inside (φ key) ξ center letter).1
  have rp := ForcingJet.scale openU inside ρ (gaussianPrimary_positionAmplitude_slow (N+1) d center a U Q Z openQ maps inside C realProfile)
  have ip := ForcingJet.scale openU inside ρ (gaussianPrimary_positionAmplitude_slow (N+1) d center b U Q Z openQ maps inside C imagProfile)
  have carrier (y : X) (hy : y ∈ U) :
      tab.phase i y = Complex.exp (((GaussianPrimary.phase ξ center y / (d:ℝ)^2 : ℝ) : ℂ)*Complex.I) := by
    rw [sameKey]
    change (∏ l ∈ m.support, Complex.exp (Complex.I*((φ l y/wave l:ℝ):ℂ))^(m l)) = _
    simp only [support,Finset.prod_singleton,m,Finsupp.single_eq_same,zpow_one,lambda,letter hy,mul_comm Complex.I]
  refine FreshTransverse.doubled_velocity_jet tab e he i key (Finsupp.single key 2)
    (Or.inl rfl) φ wave w hw sameKey lambda.ge openU inside target reg
    (ρ • P) (ρ • S) rp.smooth ip.smooth ?_
    (slow_derivative openU rp) (slow_derivative openU ip) V price ?_
  · intro y hy c
    filter_upwards [openU.mem_nhds hy] with x hx
    have re := realPos hx
    have im := imagPos hx
    change W.realField i (e.symm x) = ρ • GaussianPrimary.realPosition ξ a b center d x at re
    change W.imagField i (e.symm x) = ρ • GaussianPrimary.imagPosition ξ a b center d x at im
    rw [re,im,carrier x hx]
    let t := Complex.exp (((GaussianPrimary.phase ξ center x/(d:ℝ)^2:ℝ):ℂ)*Complex.I)
    let B₀ := t*integerComplexEnvelope P S c x
    change ((ρ*B₀.re : ℝ):ℂ)+Complex.I*((ρ*B₀.im : ℝ):ℂ) =
      t*(((ρ*P x c:ℝ):ℂ)+Complex.I*((ρ*S x c:ℝ):ℂ))
    have eq : (B₀.re:ℂ)+Complex.I*(B₀.im:ℂ) = B₀ := by simpa only [mul_comm Complex.I] using Complex.re_add_im B₀
    push_cast
    calc
      _ = (ρ:ℂ)*((B₀.re:ℂ)+Complex.I*(B₀.im:ℂ)) := by ring
      _ = _ := by rw [eq]; dsimp only [B₀,integerComplexEnvelope]; ring
  · intro x hx
    have deriv : HasFDerivAt (GaussianPrimary.phase ξ center) ξ x := by
      have a₀ : HasFDerivAt (GaussianPrimary.phase ξ center) (ξ.comp (ContinuousLinearMap.id ℝ X)) x :=
        ξ.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const center)
      simpa only [ContinuousLinearMap.comp_id] using a₀
    have atX := (letter.eventuallyEq_of_mem (openU.mem_nhds hx)).fderiv_eq.trans deriv.fderiv
    have hit : (Finsupp.single key (2:ℤ)).support = {key} := by simp
    simp only [forcingWordFrequency,hit,Finset.sum_singleton,ContinuousLinearMap.smul_apply,
      atX,tangent x hx,smul_zero]

#print axioms gaussian_transverse_price


/-- The same two actual slow velocities pay the half-source on the
native symmetric quotient. Both the slow velocity factors carry d.
The mask and both moving arguments are charged at that same width. -/
theorem primary_transverse_price {S F : Type*} {q : ℕ}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (site : Site) (U : Weight)
    (named : ∀ i, U.label i = Finsupp.single (.inl i.val) 1) (slot : Fin U.weight.count)
    («D» : MixedIntegerWord Key L S F n q)
    (dbl : «D».label = Finsupp.single (.inl slot.val) 2)
    (N : ℕ) (d : Pos) (Ω Q Z : Set X)
    (op : IsOpen Ω) (openQ : IsOpen Q) (inside : Z ⊆ Ω)
    (center : X) (ξ : StrongDual ℝ X) (a b : X → Y) (ρ C : ℝ)
    (maps : MapsTo (GaussianPrimary.offset center d) Ω Q)
    (re : ForcingJet (N+1) UnitWidth Q (GaussianPrimary.offset center d '' Z)
      (fun y ↦ GaussianPrimary.envelope y • a y) C)
    (im : ForcingJet (N+1) UnitWidth Q (GaussianPrimary.offset center d '' Z)
      (fun y ↦ GaussianPrimary.envelope y • b y) C)
    (mask : X → ℝ) {μ : ℝ} (mprice : ForcingJet N d Ω Z mask μ)
    (V V' : X → X) {c c' : ℝ} (vt : ∀ y ∈ Ω, ξ (V y) = 0) (vt' : ∀ y ∈ Ω, ξ (V' y) = 0)
    (vp : ForcingJet N d Ω Z V c) (vp' : ForcingJet N d Ω Z V' c') :
    let o := «D».source
    let e := site.chart o
    let k : Key := .inl slot.val
    let W := «D».withFoldedSource j site U U U 0 mask
    let pair := fun y ↦ j.symm (symmetricSquareProduct X (V y) (V' y))
    let fee := (2:ℝ)^N*((d:ℝ)*(|ρ| *C))
    let price := (2:ℝ)^N*μ*((2:ℝ)^N*(fee*c)*(fee*c'))/2
    e ∈ maximalAtlas IM ∞ M → Ω ⊆ e.target →
    site.wavelength o k = (d:ℝ)^2 →
    EqOn (site.phase o k) (GaussianPrimary.phase ξ center) Ω →
    EqOn (U.weight.realField slot ∘ (e.symm : X → M)) (ρ • GaussianPrimary.realPosition ξ a b center d) Ω →
    EqOn (U.weight.imagField slot ∘ (e.symm : X → M)) (ρ • GaussianPrimary.imagPosition ξ a b center d) Ω →
    ForcingJet N d Ω Z (fun y ↦ W.forcing.1 y (pair y)/2) price ∧
      ForcingJet N d Ω Z (fun y ↦ W.forcing.2 y (pair y)/2) price := by
  intro o e k W pair fee price he target wave letter realPos imagPos
  let tab := WeightCarrierTable.integer U.weight U.label (site.phase o) (site.wavelength o)
  let read := fun z u ↦ realVelocityCoefficients tab e z u (some slot)
  let r := fun y ↦ squareRead (read y (V y)) (read y (V' y))
  have same : tab.phase slot = materialIntegerPhase (Finsupp.single k 1) (site.phase o) (site.wavelength o) := by
    change materialIntegerPhase (U.label slot) _ _ = _
    rw [named]
  have g := gaussian_transverse_price slot k tab (site.phase o) (site.wavelength o) same e he
    N d wave Ω Q Z op openQ inside target center ξ a b ρ C maps letter realPos imagPos re im
  have h := square_charge op inside (g V vt vp) (g V' vt' vp')
  have realJet := ForcingJet.scale op inside (1/2:ℝ) (ForcingJet.product op inside mprice h.1)
  have imagJet := ForcingJet.scale op inside (1/2:ℝ) (ForcingJet.product op inside mprice h.2)
  have cost : |(1/2:ℝ)| *((2:ℝ)^N*μ*((2:ℝ)^N*(fee*c)*(fee*c'))) = price := by
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    dsimp [price]; ring
  have exactHalf (y) (hy : y ∈ Ω) :
      ((W.forcing.1 y (pair y):ℂ)+Complex.I*(W.forcing.2 y (pair y):ℂ))/2 =
        (mask y:ℂ)*r y/2 :=
    primary_half_principal j site U named slot «D» dbl mask y (target hy) (V y) (V' y)
  have rawHalf (y) (hy : y ∈ Ω) :
      (W.forcing.1 y (pair y):ℂ)+Complex.I*(W.forcing.2 y (pair y):ℂ) =
        (mask y:ℂ)*r y := by
    have val := congrArg (fun z : ℂ ↦ z*2) (exactHalf y hy)
    simpa only [div_mul_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0)] using val
  rw [←cost]
  constructor
  · refine ForcingJet.congr op inside realJet ?_
    intro y hy
    have val := congrArg Complex.re (rawHalf y hy)
    change W.forcing.1 y (pair y)/2 = (1/2)*(mask y * (r y).re)
    simp [Complex.mul_re,Complex.mul_im] at val
    linarith
  · refine ForcingJet.congr op inside imagJet ?_
    intro y hy
    have val := congrArg Complex.im (rawHalf y hy)
    change W.forcing.2 y (pair y)/2 = (1/2)*(mask y * (r y).im)
    simp [Complex.mul_re,Complex.mul_im] at val
    linarith

#print axioms primary_transverse_price

#print axioms along_price
#print axioms doubled_charge
end CriticalEmbedding.Convergence.FreshRegister
end
