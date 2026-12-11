import CriticalEmbedding.Endpoint.PhysicalAngularSpatialQuadrature
import CriticalEmbedding.Endpoint.FixedMomentPrimary
import CriticalEmbedding.Endpoint.PhysicalPrimaryStressBudget
import CriticalEmbedding.Convergence.PhysicalSpatialPrimaryBudgets

/-!
# Linear primary fields on a physical lattice

A physical position carries the square root of the mass used by its
Hermitian tensor. The angular nodes and corrected weights are fixed at
each center while differentiating in the observer. A Gaussian lattice
sum pays the spatial mass. Restoring its square root costs exactly
`(d/r)^(n/2)`, independently of the number of active centers.
-/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology Classical InnerProductSpace NNReal ComplexOrder MatrixOrder
namespace CriticalEmbedding.Endpoint
open Convergence Convergence.Smoothing PrimaryGaussianTransport

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
variable {n N : ℕ}
local notation "X" => E n
local notation "Ix" => Fin n → ℤ
local notation "Pos" => {r : ℝ // 0<r}

section Weights
variable {Θ V : Type*} [MeasurableSpace Θ] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- The law may vary independently between the centers. Its total
mass is restored after the positive angular rule has been normalized. -/
structure PhysicalSiteSampling (Θ V : Type*) [MeasurableSpace Θ] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (S : Finset (Fin n → ℤ)) (N : ℕ) where
  law : ↥S → Measure Θ
  finite : ∀ i, IsFiniteMeasure (law i)
  moments : ↥S → Θ → V
  rule : ∀ i, PositiveMomentRule (samplingProbability (law i)) (moments i) N

namespace PhysicalSiteSampling
variable {S : Finset (Fin n → ℤ)} («D» : PhysicalSiteSampling Θ V S N)

def center (r : Pos) (i : ↥S) : X := physicalLatticeSite (r:ℝ) i.val

def amplitude (r d : Pos) (χ : X → ℝ) (t : X → ℝ≥0) (i : ↥S) (a : Fin N) : ℝ :=
  let z := center r i
  χ z*physicalPacketRoot n r d (t z) ((«D».law i).real univ*(«D».rule i).weight a)

/-- Both cutoffs appear when the same linear wave is squared. -/
theorem diagonal_amplitude (r d : Pos) (χ : X → ℝ) (t : X → ℝ≥0) (i : ↥S) :
    (∑ a,(«D».amplitude r d χ t i a)^2)=
      (χ (center r i))^2*((r:ℝ)/(d:ℝ))^n*(«D».law i).real univ*(t (center r i):ℝ) := by
  have eq (a : Fin N) :
      («D».amplitude r d χ t i a)^2 =
        (χ (center r i)^2*((r:ℝ)/(d:ℝ))^n*(«D».law i).real univ*(t (center r i):ℝ))*
          («D».rule i).weight a := by
    unfold amplitude physicalPacketRoot
    rw [mul_pow, mul_pow,
      Real.sq_sqrt (mul_nonneg (pow_nonneg (div_nonneg r.property.le d.property.le) _)
        (mul_nonneg MeasureTheory.measureReal_nonneg ((«D».rule i).positive a).le)),
      Real.sq_sqrt (t (center r i)).coe_nonneg]
    ring
  simp_rw [eq]
  rw [← Finset.mul_sum,(«D».rule i).total,mul_one]

/-- The diagonal of the very same squared amplitudes integrates the
original moment, including at a site of zero total angular mass. -/
theorem diagonal_original_moment (r d : Pos) (χ : X → ℝ) (t : X → ℝ≥0) (i : ↥S) :
    (∑ a,(«D».amplitude r d χ t i a)^2 • «D».moments i ((«D».rule i).node a)) =
      (χ (center r i)^2*((r:ℝ)/(d:ℝ))^n*(t (center r i):ℝ)) •
        (∫ θ,«D».moments i θ ∂(«D».law i)) := by
  letI := «D».finite i
  rw [←original_positive_rule_exact («D».law i) («D».rule i) («D».moments i) («D».rule i).moment,
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [smul_smul]
  apply congrArg (fun e : ℝ => e • «D».moments i ((«D».rule i).node a))
  unfold amplitude physicalPacketRoot
  rw [mul_pow, mul_pow,
    Real.sq_sqrt (mul_nonneg (pow_nonneg (div_nonneg r.property.le d.property.le) _)
      (mul_nonneg MeasureTheory.measureReal_nonneg ((«D».rule i).positive a).le)),
    Real.sq_sqrt (t (center r i)).coe_nonneg]
  ring

theorem abs_amplitude (r d : Pos) (χ : X → ℝ) (t : X → ℝ≥0) (i : ↥S) (a : Fin N) :
    |«D».amplitude r d χ t i a| =
      Real.sqrt (((r:ℝ)/(d:ℝ))^n)*
        (|χ (center r i)| * Real.sqrt ((«D».law i).real univ)*Real.sqrt (t (center r i):ℝ))*
        Real.sqrt ((«D».rule i).weight a) := by
  rw [amplitude,abs_mul,abs_of_nonneg (show 0≤physicalPacketRoot n r d _ _ from
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),physicalPacketRoot,
    Real.sqrt_mul (pow_nonneg (div_nonneg r.property.le d.property.le) _),
    Real.sqrt_mul MeasureTheory.measureReal_nonneg]
  ring

/-- Width-independent budget for the cutoff, original angular mass and
intensity evaluated at a physical center. -/
def centerPrice (r : Pos) (χ : X → ℝ) (t : X → ℝ≥0) (i : ↥S) : ℝ :=
  |χ (center r i)| * Real.sqrt ((«D».law i).real univ)*Real.sqrt (t (center r i):ℝ)

theorem centerPrice_le (r : Pos) (χ : X → ℝ) (t : X → ℝ≥0) (i : ↥S)
    (A M T : ℝ) (cut : |χ (center r i)|≤A) (mass : («D».law i).real univ≤M)
    (intensity : (t (center r i):ℝ)≤T) :
    «D».centerPrice r χ t i≤A*Real.sqrt M*Real.sqrt T := by
  unfold centerPrice
  exact mul_le_mul (mul_le_mul cut (Real.sqrt_le_sqrt mass) (Real.sqrt_nonneg _)
    ((abs_nonneg _).trans cut)) (Real.sqrt_le_sqrt intensity) (Real.sqrt_nonneg _)
    (mul_nonneg ((abs_nonneg _).trans cut) (Real.sqrt_nonneg _))

/-- Inverting the spatial square root gives the physical center loss. -/
theorem root_spatial_mass (n : ℕ) (r d : Pos) :
    ((d:ℝ)/(r:ℝ))^((n:ℝ)/2)*((r:ℝ)/(d:ℝ))^n=Real.sqrt (((r:ℝ)/(d:ℝ))^n) := by
  let u := ((r:ℝ)/(d:ℝ))^n
  have hu : 0<u := pow_pos (div_pos r.property d.property) _
  have hr : ((d:ℝ)/(r:ℝ))^((n:ℝ)/2) = Real.sqrt (((d:ℝ)/(r:ℝ))^n) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_mul (div_nonneg d.property.le r.property.le)]
    congr 1
    ring
  have inv : ((d:ℝ)/(r:ℝ))^n=u⁻¹ := by
    dsimp only [u]
    rw [←inv_pow,inv_div]
  rw [hr,inv,Real.sqrt_inv]
  change (Real.sqrt u)⁻¹*u=Real.sqrt u
  calc
    _ = (Real.sqrt u)⁻¹*(Real.sqrt u*Real.sqrt u) := by rw [←sq,Real.sq_sqrt hu.le]
    _ = _ := by rw [←mul_assoc,inv_mul_cancel₀ (Real.sqrt_pos.2 hu).ne',one_mul]

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The retained sites and the good angular representatives of those
sites are the only labels in this sum. -/
def field (r d : Pos) (χ : X → ℝ) (t : X → ℝ≥0) (f : ↥S → Fin N → X → B) (x : X) : B :=
  ∑ i : ↥S,∑ a,«D».amplitude r d χ t i a • f i a x

theorem field_jet (J : ℕ) (v r d : Pos) (χ : X → ℝ) (t : X → ℝ≥0)
    (f : ↥S → Fin N → X → B) (O : Set X) (op : IsOpen O) (x : X) (hx : x∈O)
    (p : ↥S → Fin N → ℝ) (paid : ∀ i a,ForcingJet J v O {x} (f i a) (p i a)) :
    ForcingJet J v O {x} («D».field r d χ t f) (∑ i : ↥S,∑ a,|«D».amplitude r d χ t i a| * p i a) := by
  have sub : ({x}:Set X)⊆O := singleton_subset_iff.mpr hx
  exact ForcingJet.sum op sub Finset.univ _ _ (fun i _ =>
    ForcingJet.sum op sub Finset.univ _ _ (fun a _ =>
      ForcingJet.scale op sub («D».amplitude r d χ t i a) (paid i a)))

/-- Eliminate both finite sums. The angular factor is the square root
of the early number of angular strata. The number of spatial sites
does not enter. -/
theorem gaussian_sum_price (r d : Pos) (χ : X → ℝ) (t : X → ℝ≥0) (x : X)
    (c A B M : ℝ) (hA : 0≤A) (hB : 0≤B) (cut : ∀ i,«D».centerPrice r χ t i≤A)
    (mass : ((r:ℝ)/(d:ℝ))^n*
      (∑ i ∈ S,Real.exp (-c*‖siteOffset d x (physicalLatticeSite (r:ℝ) i)‖^2))≤M)
    (p : ↥S → Fin N → ℝ)
    (cap : ∀ i a,p i a≤B*Real.exp (-c*‖siteOffset d x (center r i)‖^2)) :
    (∑ i : ↥S,∑ a,|«D».amplitude r d χ t i a| * p i a)≤
      (A*Real.sqrt N*B*M)*((d:ℝ)/(r:ℝ))^((n:ℝ)/2) := by
  let mesh := ((r:ℝ)/(d:ℝ))^n
  let loss := ((d:ℝ)/(r:ℝ))^((n:ℝ)/2)
  let g := fun i : Ix => Real.exp (-c*‖siteOffset d x (physicalLatticeSite (r:ℝ) i)‖^2)
  have hl : 0≤loss := Real.rpow_nonneg (div_nonneg d.property.le r.property.le) _
  have atCenter (i : ↥S) : (∑ a,|«D».amplitude r d χ t i a| * p i a) ≤
      (Real.sqrt mesh*A*Real.sqrt N*B)*g i.val := by
    have nn : 0≤«D».centerPrice r χ t i := by dsimp [centerPrice]; positivity
    calc
      _ = (Real.sqrt mesh*«D».centerPrice r χ t i)*(∑ a,Real.sqrt ((«D».rule i).weight a)*p i a) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [«D».abs_amplitude]
        dsimp only [centerPrice,mesh]
        ring
      _ ≤ (Real.sqrt mesh*A)*(Real.sqrt N*(B*g i.val)) := by
        have angular := («D».rule i).sqrt_weight_budget (C:=B*g i.val)
          (mul_nonneg hB (Real.exp_pos _).le) (cap i)
        exact (mul_le_mul_of_nonneg_left angular (mul_nonneg (Real.sqrt_nonneg _) nn)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cut i) (Real.sqrt_nonneg _))
            (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hB (Real.exp_pos _).le)))
      _ = _ := by ring
  calc
    _ ≤ ∑ i : ↥S,(Real.sqrt mesh*A*Real.sqrt N*B)*g i.val :=
      Finset.sum_le_sum fun i _ => atCenter i
    _ = (A*Real.sqrt N*B)*loss*(mesh*∑ i ∈ S,g i) := by
      rw [← Finset.mul_sum, Finset.sum_coe_sort S g]
      dsimp only [mesh, loss]
      rw [← root_spatial_mass n r d]
      ring
    _ ≤ _ := by
      have le := mul_le_mul_of_nonneg_left mass (mul_nonneg (mul_nonneg
        (mul_nonneg hA (Real.sqrt_nonneg (N : ℝ))) hB) hl)
      dsimp only [g,mesh,loss] at *
      linarith only [le,show A*Real.sqrt N*B*((d:ℝ)/(r:ℝ))^((n:ℝ)/2)*M=
        A*Real.sqrt N*B*M*((d:ℝ)/(r:ℝ))^((n:ℝ)/2) by ring]

/-- The spatial constant is fixed on the center support before selecting
the radii, active centers, angular data, or the number of angular nodes. -/
theorem exists_field_lattice_price (K : Set X) (compact : IsCompact K) (c : ℝ) (hc : 0<c) :
    ∃ M > (0:ℝ),∀ (r d v : Pos),(r:ℝ)≤d → (d:ℝ)≤1 → ∀ (S : Finset Ix),
      (∀ i∈S,physicalLatticeSite (r:ℝ) i∈K) → ∀ (N : ℕ) («D» : PhysicalSiteSampling Θ V S N),
      ∀ (χ : X → ℝ) (t : X → ℝ≥0) (A B₀ : ℝ),0≤A → 0≤B₀ → (∀ i,«D».centerPrice r χ t i≤A) →
      ∀ (J : ℕ) (f : ↥S → Fin N → X → B) (O : Set X),IsOpen O → ∀ x∈O,
      (∀ i a,ForcingJet J v O {x} (f i a) (B₀*Real.exp (-c*‖siteOffset d x (center r i)‖^2))) →
      ForcingJet J v O {x} («D».field r d χ t f) ((A*Real.sqrt N*B₀*M)*((d:ℝ)/(r:ℝ))^((n:ℝ)/2)) := by
  obtain ⟨M,hM,gauss⟩ := exists_compact_physical_gaussian_mass K compact c hc
  refine ⟨M,hM,?_⟩
  intro r d v rd d1 S hits N «D» χ t A B₀ hA hB cut J f O op x hx inputs
  exact («D».field_jet J v r d χ t f O op x hx _ inputs).increase
    («D».gaussian_sum_price r d χ t x c A B₀ M hA hB cut (gauss r d rd d1 x S hits) _ (fun _ _ => le_rfl))

end PhysicalSiteSampling
end Weights

section ActualFields
variable {Θ V : Type*} [MeasurableSpace Θ] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]
open PhysicalSiteSampling

/-- Actual complex carriers with their original anisotropic Hessians. An
angular point may select different material parameters at every site. -/
theorem exists_lattice_primary_carrier_price {P : Type*} [TopologicalSpace P]
    (K : Set P) (hk : IsCompact K) (H : P → Matrix (Fin n) (Fin n) ℂ) (ξ : P → StrongDual ℝ X)
    (hH : ∀ i j,ContinuousOn (fun p => H p i j) K) (hξ : ContinuousOn ξ K)
    (symm : ∀ p∈K,(H p).transpose=H p)
    (pos : ∀ p∈K,(CriticalEmbedding.NewBatch06.phaseImaginaryWeight (H p)).PosDef)
    (W : Set X) (hw : IsCompact W) (J : ℕ) :
    ∃ C > (0:ℝ),∀ (r d v : Pos),(r:ℝ)≤d → (d:ℝ)≤1 → (v:ℝ)≤(d:ℝ)^2 →
      ∀ S : Finset Ix,(∀ i∈S,physicalLatticeSite (r:ℝ) i∈W) →
      ∀ (N : ℕ) («D» : PhysicalSiteSampling Θ V S N) (key : ↥S → Θ → P),
      (∀ i a,key i ((«D».rule i).node a)∈K) → ∀ (χ : X → ℝ) (t : X → ℝ≥0) (A : ℝ),
      0≤A → (∀ i,«D».centerPrice r χ t i≤A) → ∀ x : X,
      let f := fun i a => let p := key i ((«D».rule i).node a)
        primaryCarrier (H p) (ξ p) (center r i) d
      ForcingJet J v univ {x} («D».field r d χ t f)
        ((A*Real.sqrt N*C)*((d:ℝ)/(r:ℝ))^((n:ℝ)/2)) := by
  obtain ⟨c,hc,B,hB,native⟩ := exists_compact_primaryCarrier_moments K hk H ξ hH hξ symm pos J 0
  obtain ⟨M,hM,all⟩ := exists_field_lattice_price (Θ:=Θ) (V:=V) (B:=ℂ) W hw c hc
  refine ⟨B*M,mul_pos hB hM,?_⟩
  intro r d v rd d1 vd S hit N «D» key labels χ t A hA cut x f
  have each (i : ↥S) (a : Fin N) : ForcingJet J v univ {x} (f i a)
      (B*Real.exp (-c*‖siteOffset d x (center r i)‖^2)) := by
    have smooth : ContDiffOn ℝ ∞ (f i a) univ :=
      (primaryCarrier_smooth (H (key i ((«D».rule i).node a))) (ξ (key i ((«D».rule i).node a))) (center r i) d).contDiffOn
    refine ⟨smooth,smooth.of_le (by simp),mul_nonneg hB.le (Real.exp_pos _).le,?_⟩
    intro k hk y hy
    have yx := Set.mem_singleton_iff.mp hy
    subst y
    simpa only [pow_zero,one_mul,siteOffset,primaryOffset,f] using
      native _ (labels i a) (center r i) x d v d.property d1 v.property vd k hk
  have h := all r d v rd d1 S hit N «D» χ t A B hA hB.le cut J f univ isOpen_univ x (mem_univ _) each
  convert h using 1 <;> ring

open GlobalEmbedding.Continuation in
/-- Freeze the center before differentiating the scaled envelope. The
unweighted derivative is taken at its original native offset. -/
theorem profile_at_site_jet {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (J : ℕ) (f : X → B) (smooth : ContDiff ℝ ∞ f) (z x : X) (d v : Pos)
    (vd : (v:ℝ)≤d) (C : ℝ) (hC : 0≤C)
    (price : ∀ j≤J,‖iteratedFDeriv ℝ j f (siteOffset d x z)‖≤C) :
    ForcingJet J v univ {x} (fun y => f (siteOffset d y z)) C := by
  have reg : ContDiff ℝ ∞ (fun y => f (siteOffset d y z)) :=
    smooth.comp ((contDiff_id.sub contDiff_const).const_smul (d:ℝ)⁻¹)
  refine ⟨reg.contDiffOn,reg.contDiffOn.of_le (by simp),hC,?_⟩
  intro k hk y hy
  have yx := Set.mem_singleton_iff.mp hy
  subst y
  have scale : (d:ℝ)^k • iteratedFDeriv ℝ k (fun y => f (siteOffset d y z)) x =
      iteratedFDeriv ℝ k f (siteOffset d x z) := by
    let g := f ∘ slowDilation («D»:=X) (d:ℝ)⁻¹ (inv_ne_zero d.property.ne')
    change (d:ℝ)^k • iteratedFDeriv ℝ k (fun y => g (y-z)) x = _
    rw [iteratedFDeriv_comp_sub (𝕜:=ℝ), show iteratedFDeriv ℝ k g (x-z) =
      (d:ℝ)⁻¹^k • iteratedFDeriv ℝ k f ((d:ℝ)⁻¹ • (x-z)) from
      iteratedFDeriv_slowDilation f _ _ _ _, smul_smul, ← mul_pow,
      mul_inv_cancel₀ d.property.ne', one_pow, one_smul] <;> rfl
  have eq := congrArg norm scale
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos d.property _)] at eq
  change (d:ℝ)^k*‖iteratedFDeriv ℝ k (fun y => f (siteOffset d y z)) x‖=
    ‖iteratedFDeriv ℝ k f (siteOffset d x z)‖ at eq
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.property.le vd _) (norm_nonneg _)).trans
    (eq.le.trans (price k hk))

/-- The real affine rotation of the two growing material profiles.
The envelope already contains their common quadratic chirp. -/
def physicalAffinePosition {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (p q : X → B) (ξ : StrongDual ℝ X) (z : X) (d : Pos) (x : X) : B :=
  let w := (d:ℝ)^2
  let y := siteOffset d x z
  let θ := GaussianPrimary.phase ξ z x/w
  w • (Real.cos θ • p y-Real.sin θ • q y)

/-- Restore the native affine oscillation on the original pair of
real Gaussian profiles. Both real products use the very same phase. -/
theorem physical_rotation_at_site {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (J : ℕ) (p q : X → B) (sp : ContDiff ℝ ∞ p) (sq : ContDiff ℝ ∞ q)
    (z x : X) (ξ : StrongDual ℝ X) (d v : Pos) (vd : (v:ℝ)≤d) (fast : (v:ℝ)≤(d:ℝ)^2)
    (C : ℝ) (hC : 0≤C) (cp : ∀ j≤J,‖iteratedFDeriv ℝ j p (siteOffset d x z)‖≤C)
    (cq : ∀ j≤J,‖iteratedFDeriv ℝ j q (siteOffset d x z)‖≤C) :
    ForcingJet J v univ {x} (physicalAffinePosition p q ξ z d)
      ((d:ℝ)^2*(2*(2:ℝ)^J*(max 1 ‖ξ‖)^J*C)) := by
  let w : Pos := ⟨(d:ℝ)^2,sq_pos_of_pos d.property⟩
  have hz : ({x}:Set X)⊆univ := subset_univ _
  have trig {g : ℝ → ℝ} (sm : ContDiff ℝ ∞ g) (bounded : ∀ k x,|iteratedDeriv k g x|≤1) :=
    (spatialPrimary_affine_trig g sm bounded ξ z w J univ {x}).change_width (v:=v)
      (U':=univ) (Z':={x}) (le_refl J) Subset.rfl Subset.rfl
  have narrow : max 1 ((v:ℝ)/(w:ℝ))=1 := max_eq_left ((div_le_one w.property).2 fast)
  have cs := trig Real.contDiff_cos Real.abs_iteratedDeriv_cos_le_one
  have sn := trig Real.contDiff_sin Real.abs_iteratedDeriv_sin_le_one
  simp only [narrow,one_pow,one_mul] at cs sn
  have left := ForcingJet.product isOpen_univ hz cs (profile_at_site_jet J p sp z x d v vd C hC cp)
  have right := ForcingJet.product isOpen_univ hz sn (profile_at_site_jet J q sq z x d v vd C hC cq)
  have rotate := ForcingJet.scale isOpen_univ hz ((d:ℝ)^2) (ForcingJet.sub isOpen_univ hz left right)
  apply rotate.increase
  rw [abs_of_nonneg (sq_nonneg _)]
  exact le_of_eq (by ring)

variable {I P : Type*} [Fintype I] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Both physical channels. The imaginary part uses the same phase on
the ordered pair (imaginary profile, negative real profile). -/
def growingSitePosition (A : GrowingPrimaryMenu I P n) (p : P) (cut imag : Bool) (ρ : ℝ)
    (z : X) (d : Pos) : X → E (criticalDim n) :=
  let f := fun im => growingPrimaryProfile (A.mark p) A.cutoff A.coordinate A.grade A.powers cut im ρ
  physicalAffinePosition (f imag) (if imag then -(f false) else f true) (A.mark p).frequency z d

/-- A cut or uncut physical position, or their difference, is assembled
before summing over sites. Here the affine carrier and Gaussian phases
are left intact, including in the difference on the outer annulus. -/
def growingSiteReading (A : GrowingPrimaryMenu I P n) (p : P) (cut diff imag : Bool) (ρ : ℝ)
    (z : X) (d : Pos) : X → E (criticalDim n) :=
  if diff then growingSitePosition A p true imag ρ z d-growingSitePosition A p false imag ρ z d
  else growingSitePosition A p cut imag ρ z d

private theorem growing_site_delta (A : GrowingPrimaryMenu I P n) (p : P) (im : Bool) (ρ : ℝ) (z : X) (d : Pos) :
    let f := fun c i => growingPrimaryProfile (A.mark p) A.cutoff A.coordinate A.grade A.powers c i ρ
    let Δ := fun i => f true i-f false i
    growingSiteReading A p false true im ρ z d=
      physicalAffinePosition (Δ im) (if im then -(Δ false) else Δ true) (A.mark p).frequency z d := by
  intro f Δ
  funext x
  cases im <;> simp only [growingSiteReading,growingSitePosition,physicalAffinePosition,Bool.false_eq_true,if_false,
    if_true,Pi.sub_apply,Pi.neg_apply,f,Δ,smul_sub,smul_neg] <;> abel

/-- Fixed compact material, arbitrary angular nodes and cutoff radius.
The outer cutoff error retains every requested power of ρ even after
the linear center loss. -/
theorem exists_lattice_growing_position_price (A : GrowingPrimaryMenu I P n)
    (plateau : ∀ y,‖y‖<1 → A.cutoff y=1) (W : Set X) (hw : IsCompact W) (J L : ℕ) :
    ∃ C > (0:ℝ),∀ (r d v : Pos),(r:ℝ)≤d → (d:ℝ)≤1 → (v:ℝ)≤(d:ℝ)^2 →
      ∀ S : Finset Ix,(∀ i∈S,physicalLatticeSite (r:ℝ) i∈W) →
      ∀ (N : ℕ) («D» : PhysicalSiteSampling Θ V S N) (key : ↥S → Θ → P),
      (∀ i a,key i ((«D».rule i).node a)∈A.parameters) →
      ∀ (χ : X → ℝ) (t : X → ℝ≥0) (T : ℝ),0≤T → (∀ i,«D».centerPrice r χ t i≤T) →
      ∀ ρ∈Icc (0:ℝ) 1,∀ cut diff imag : Bool,∀ x : X,
      let f := fun i a => growingSiteReading A (key i ((«D».rule i).node a)) cut diff imag ρ (center r i) d
      ForcingJet J v univ {x} («D».field r d χ t f)
        ((T*Real.sqrt N*C)*((d:ℝ)^2*(if diff then ρ^L else 1))*((d:ℝ)/(r:ℝ))^((n:ℝ)/2)) := by
  obtain ⟨F,hF⟩ := exists_primary_frequency_price (fun p => (A.mark p).frequency) A.parameters A.compactParameters A.smoothMark.frequency.continuous.continuousOn
  obtain ⟨B,hB,profiles⟩ := growingPrimary_position_moments A.mark A.smoothMark A.cutoff A.compactCutoff
    A.smoothCutoff A.coordinate A.grade A.powers A.parameters A.compactParameters A.dampingFloor A.positive A.coercive J 0
  obtain ⟨B',hB',tail⟩ := growingPrimary_position_tail A.mark A.smoothMark A.cutoff A.compactCutoff
    A.smoothCutoff plateau A.coordinate A.grade A.powers A.parameters A.compactParameters A.dampingFloor
    A.positive A.coercive J L
  let c := A.dampingFloor/4
  have hc : 0<c := div_pos A.positive (by norm_num)
  obtain ⟨M,hM,all⟩ := exists_field_lattice_price (Θ:=Θ) (V:=V) (B:=E (criticalDim n)) W hw c hc
  let U := 2*(2:ℝ)^J*(max 1 (F:ℝ))^J*(B+B')
  have maxPos : 0<max 1 (F:ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hU : 0<U := by dsimp only [U]; positivity
  refine ⟨U*M,mul_pos hU hM,?_⟩
  intro r d v rd d1 fast S hit N «D» key params χ t T hT cutCap ρ hρ cut diff im x f
  let gain := if diff then ρ^L else 1
  have hg : 0≤gain := by
    dsimp only [gain]
    split
    · exact pow_nonneg hρ.1 _
    · exact zero_le_one
  have slow : (v:ℝ)≤d := fast.trans (by nlinarith [mul_nonneg d.property.le (sub_nonneg.mpr d1)])
  have each (i : ↥S) (a : Fin N) : ForcingJet J v univ {x} (f i a)
      (((d:ℝ)^2*gain*U)*Real.exp (-c*‖siteOffset d x (center r i)‖^2)) := by
    let p := key i ((«D».rule i).node a)
    let z := center r i
    let y := siteOffset d x z
    let g := Real.exp (-c*‖y‖^2)
    let u := fun cut im => growingPrimaryProfile (A.mark p) A.cutoff A.coordinate A.grade A.powers cut im ρ
    let b := fun i => if diff then u true i-u false i else u cut i
    have reg (i) : ContDiff ℝ ∞ (b i) := by
      dsimp only [b]; split
      · exact (growingPrimaryProfile_smooth _ _ A.smoothCutoff _ _ _ _ _ _).sub
          (growingPrimaryProfile_smooth _ _ A.smoothCutoff _ _ _ _ _ _)
      · exact growingPrimaryProfile_smooth _ _ A.smoothCutoff _ _ _ _ _ _
    have bd (i' : Bool) (j : ℕ) (hj : j≤J) :
        ‖iteratedFDeriv ℝ j (b i') y‖≤gain*(B+B')*g := by
      cases diff
      · simpa only [b,Bool.false_eq_true,if_false,gain,one_mul,pow_zero,g,c,p,u,y] using
          (show ‖iteratedFDeriv ℝ j (u cut i') y‖≤B*g by simpa only [pow_zero,one_mul,u,g,c] using profiles cut i' ρ hρ p (params i a) y j hj).trans
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB'.le) (Real.exp_pos _).le)
      · have next := tail i' ρ hρ p (params i a) y j hj
        apply next.trans
        change ρ^L*(B'*g) ≤ ρ^L*(B+B')*g
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left hB.le) (Real.exp_pos _).le) (pow_nonneg hρ.1 _)
    let q := if im then -(b false) else b true
    have qs : ContDiff ℝ ∞ q := by dsimp only [q]; split <;> first | exact (reg false).neg | exact reg true
    have qj (j : ℕ) (hj : j≤J) : ‖iteratedFDeriv ℝ j q y‖≤gain*(B+B')*g := by
      dsimp only [q]; split
      · simpa only [iteratedFDeriv_neg,norm_neg,Pi.neg_apply] using bd false j hj
      · exact bd true j hj
    have eq : f i a=physicalAffinePosition (b im) q (A.mark p).frequency z d := by
      cases diff
      · rfl
      · exact growing_site_delta A p im ρ z d
    rw [eq]
    apply (physical_rotation_at_site J _ _ (reg im) qs z x _ d v slow fast (gain*(B+B')*g)
      (mul_nonneg (mul_nonneg hg (add_nonneg hB.le hB'.le)) (Real.exp_pos _).le) (bd im) qj).increase
    have freq := pow_le_pow_left₀ (le_max_of_le_left zero_le_one) (max_le_max_left 1 (hF p (params i a))) J
    dsimp only [U]
    calc
      _ ≤ (d:ℝ)^2*(2*(2:ℝ)^J*(max 1 (F:ℝ))^J*(gain*(B+B')*g)) := by gcongr
      _ = _ := by ring
  have paid := all r d v rd d1 S hit N «D» χ t T ((d:ℝ)^2*gain*U) hT
    (mul_nonneg (mul_nonneg (sq_nonneg _) hg) hU.le) cutCap J f univ isOpen_univ x (mem_univ _) each
  convert paid using 1 <;> dsimp only [gain] <;> ring

end ActualFields

section PhysicalStress
open CriticalEmbedding.Phase1 CriticalEmbedding.Installation CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch06
variable {κ S₀ : Type*} [Fintype κ] [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀]
  [FiniteDimensional ℝ S₀]
local notation "e₀" => EuclideanSpace.basisFun (Fin n) ℝ
local notation "Col" => Fin n → MvPolynomial (Fin n) ℂ

/-- The principal matrix is linear in the angular frequency. Read its
spatial derivatives from the finitely many actual directional matrices.
This buys one segment price uniformly before selecting the frequencies. -/
theorem exists_uniform_physical_symbol_segments (j : S₀ ≃ₗ[ℝ] SymmetricSquare X)
    (G : X → E (criticalDim n)) (rows : X → κ → S₀) (O K : Set X) (op : IsOpen O)
    (compact : IsCompact K) (inside : K⊆O) (g : ContDiffOn ℝ ∞ G O)
    (imm : ∀ y∈O,Function.Injective (fderiv ℝ G y)) (rr : ∀ a,ContDiffOn ℝ ∞ (fun y => rows y a) O)
    (J s : ℕ) (A : ℝ) (hA : 0≤A) :
    ∃ C ≥ (0:ℝ),∀ ξ : StrongDual ℝ X,‖ξ‖≤A → ∀ m : ℝ,∀ z Y : X,∀ d : ℝ,∀ b : Pos,
      (b:ℝ)≤1 → (∀ t∈Icc (0:ℝ) 1,z+(t*d*(Real.sqrt (2*m))⁻¹) • Y∈K) →
      (physicalStressArrays j G rows ξ).Segment J s m z Y d b C := by
  classical
  let T := physicalStressArrays j G rows 0
  have reg := physicalStressArrays_regular j G rows 0 O op g imm rr
  let Z := (Unit ⊕ Fin n) × κ × Fin n
  let read (a : Z) (y : X) := Sum.elim (fun _ => T.connection y a.2.1 a.2.2)
    (fun l => T.direction l y a.2.1 a.2.2) a.1
  have sr (a : Z) : ContDiffOn ℝ ∞ (read a) O := by
    rcases a with ⟨u,a,i⟩
    cases u with
    | inl _ => exact reg.2.1 a i
    | inr l => exact reg.2.2 l a i
  obtain ⟨B,hB,raw⟩ := exists_compact_coefficient_jet_price (fun _ : Z => K) (fun _ => compact)
    read (fun a y hy => (sr a).contDiffAt (op.mem_nhds (inside hy))) 0 (s+1+J)
  let C := (1+(n:ℝ)*A)*B
  have bC : B≤C := by dsimp only [C]; nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hA) hB]
  refine ⟨C,hB.trans bC,?_⟩
  intro ξ freq m z Y d b b1 track
  have fund (a : Z) (k : ℕ) (hk : k≤s+1+J) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      ‖iteratedFDeriv ℝ k (read a) (z+(t*d*(Real.sqrt (2*m))⁻¹) • Y)‖≤B := by
    simpa only [Nat.add_zero] using raw a k hk _ (track t ht)
  have scale (β : ℕ) (p : ℝ) (hp : 0≤p) (cap : p≤C) : (b:ℝ)^β*p≤C :=
    (mul_le_of_le_one_left hp (pow_le_one₀ b.property.le b1)).trans cap
  refine ⟨?_,?_,?_⟩
  · intro q hq a i t ht h hh
    let y := z+(t*d*(Real.sqrt (2*m))⁻¹) • Y
    let k := q+1+h
    let coeff (l : Fin n) : ℂ := Complex.I*(ξ (e₀ l):ℂ)
    let f (l : Fin n) := read (Sum.inr l,a,i)
    have eq : (fun y => (Complex.I • (physicalStressArrays j G rows ξ).carrier y) a i)=
        fun y => ∑ l,coeff l • f l y := by
      funext u
      change Complex.I*physicalKernelSymbol j rows ξ u a i=_
      rw [physicalKernelSymbol_coordinates,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      exact (mul_assoc Complex.I (ξ (e₀ l):ℂ) (f l u)).symm
    apply scale _ _ (norm_nonneg _)
    rw [eq,iteratedFDeriv_fun_sum_apply (fun l _ =>
      (((sr (Sum.inr l,a,i)).contDiffAt (op.mem_nhds (inside (track t ht)))).of_le
        (show (k:ℕ∞ω)≤∞ by simp)).const_smul (coeff l))]
    calc
      _ ≤ ∑ l : Fin n,‖iteratedFDeriv ℝ k (fun u => coeff l • f l u) y‖ := norm_sum_le ..
      _ ≤ ∑ _l : Fin n,A*B := by
        apply Finset.sum_le_sum
        intro l _
        have smooth : ContDiffAt ℝ k (f l) y :=
          ((sr (Sum.inr l,a,i)).contDiffAt (op.mem_nhds (inside (track t ht)))).of_le (by simp)
        rw [iteratedFDeriv_const_smul_apply' smooth,norm_smul]
        have cf : ‖coeff l‖≤A := by
          rw [show ‖coeff l‖=‖ξ (e₀ l)‖ by simp [coeff]]
          have unit : ‖e₀ l‖=1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.norm_eq_one l
          exact (ξ.le_opNorm _).trans (by simpa only [unit,mul_one] using freq)
        exact mul_le_mul cf (fund (Sum.inr l,a,i) k (by dsimp only [k]; omega) t ht) (norm_nonneg _) hA
      _ ≤ C := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; dsimp only [C]; nlinarith
  · intro q hq l a i t ht h hh
    exact scale _ _ (norm_nonneg _) ((fund (Sum.inr l,a,i) (q+h) (by omega) t ht).trans bC)
  · intro q hq a i t ht h hh
    exact scale _ _ (norm_nonneg _) ((fund (Sum.inl (),a,i) (q-1+h) (by omega) t ht).trans bC)

/-- Absorb the offset powers from all three genuine Taylor matrices,
the degree of the coefficient columns and all carrier derivatives.
The material supplies the normalized column price before the widths. -/
theorem exists_physical_stress_gaussian_price (J s : ℕ) (m A c C C₀ F₀ : ℝ)
    (hA : 1≤A) (hc : 0<c) (hC : 0≤C) (hC₀ : 0≤C₀) (hF : 0≤F₀) :
    ∃ U > (0:ℝ),∀ (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ X),
      1+‖ξ‖+2*‖primaryHessian H‖≤A → (∀ y : X,c*‖y‖^2≤primaryDamping H y) →
      ∀ z x : X,∀ d v b : Pos,(d:ℝ)≤1 → (v:ℝ)≤(d:ℝ)^2 →
      physicalPrimaryStressPrice J s m H ξ z x d v b C C₀
        (F₀*(1+‖primaryNormalized m z d x‖)^(3*s+1)) ≤
        ((d:ℝ)^2*((d:ℝ)/(b:ℝ))^s*(d:ℝ))*U*Real.exp (-(c/2)*‖siteOffset d x z‖^2) := by
  let t := Real.sqrt (2*m)
  let a := max 1 t
  let l := max 1 |t⁻¹|
  let g := (2:ℝ)^J*l*a
  let p := 3*s+1
  let «D» := J+(s+1)+p
  let B := (2:ℝ)^J*C*A^J*a^J*(s+1)*((n:ℝ)+2)*(n:ℝ)*(2:ℝ)^J*C₀*l^J*g^(s+1)*F₀*a^p
  let Γ := («D».factorial:ℝ)*Real.exp (1+1/(2*c))
  have ha : 0≤a := zero_le_one.trans (le_max_left _ _)
  have hl : 0≤l := zero_le_one.trans (le_max_left _ _)
  have A0 : 0≤A := zero_le_one.trans hA
  have hB : 0≤B := by dsimp only [B,g]; positivity
  have hΓ : 0<Γ := by dsimp only [Γ]; positivity
  refine ⟨1+B*Γ,by positivity,?_⟩
  intro H ξ freq damp z x d v b d1 fast
  let y := primaryOffset z d x
  let u := 1+‖y‖
  let gain := (d:ℝ)^2*((d:ℝ)/(b:ℝ))^s*(d:ℝ)
  have hu : 0≤u := by dsimp only [u]; positivity
  have hd : 0<(d:ℝ) := d.property
  have hb : 0<(b:ℝ) := b.property
  have hg : 0≤gain := by dsimp only [gain]; positivity
  have normal : 1+‖primaryNormalized m z d x‖≤a*u := by
    rw [primaryNormalized,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    have st : t≤a := le_max_right _ _
    have sa : 1≤a := le_max_left _ _
    change 1+t*‖y‖≤a*(1+‖y‖)
    nlinarith [mul_le_mul_of_nonneg_right st (norm_nonneg y)]
  have obs : observerGrowth m J (primaryNormalized m z d x)≤g*u := by
    unfold observerGrowth
    change (2:ℝ)^J*l*(1+_)≤g*u
    exact (mul_le_mul_of_nonneg_left normal (mul_nonneg (by positivity) hl)).trans_eq (by dsimp [g]; ring)
  have radius := carrierJetRadius_of_native_width H ξ z d v d.property v.property.le d1 fast x A freq
  have ex : Real.exp (-primaryDamping H y)≤Real.exp (-c*‖y‖^2) :=
    Real.exp_le_exp.mpr (by linarith [damp y])
  have absorb := GaussianPrimary.absorb_gaussian_power «D» hc ‖y‖ (norm_nonneg _)
  let R := carrierJetRadius (carrierLinearIncrement H ξ z d v x) (carrierQuadraticIncrement H d v)
  have hr : 0≤R := by dsimp only [R,carrierJetRadius]; positivity
  calc
    _ ≤ (2:ℝ)^J*(C*(A*u)^J*Real.exp (-c*‖y‖^2))*
          (a^J*(((d:ℝ)^2*((d:ℝ)/(b:ℝ))^s)*
            ((d:ℝ)*(s+1)*(((n:ℝ)+2)*((n:ℝ)*((2:ℝ)^J*
              (C₀*l^J*(g*u)^(s+1))*(F₀*(a*u)^p))))))) := by
      unfold physicalPrimaryStressPrice
      change (2:ℝ)^J*(C*R^J*Real.exp (-primaryDamping H y))*
        (a^J*(((d:ℝ)^2*((d:ℝ)/(b:ℝ))^s)*
          ((d:ℝ)*(s+1)*(((n:ℝ)+2)*((n:ℝ)*((2:ℝ)^J*
            (C₀*l^J*(observerGrowth m J (primaryNormalized m z d x))^(s+1))*
              (F₀*(1+‖primaryNormalized m z d x‖)^p)))))))≤_
      have obs0 : 0≤observerGrowth m J (primaryNormalized m z d x) := by
        unfold observerGrowth
        exact mul_nonneg (mul_nonneg (by positivity) hl) (by positivity)
      have g0 : 0≤g := by dsimp only [g]; positivity
      gcongr <;> first | exact radius | exact ex | exact obs | exact normal | exact damp y | linarith only [damp y] | positivity
    _ = (gain*B)*(u^«D»*Real.exp (-c*‖y‖^2)) := by
      have splitP : u^«D»=u^J*u^(s+1)*u^p := by
        dsimp only [«D»]
        rw [pow_add u (J+(s+1)) p,pow_add u J (s+1)]
      rw [splitP]
      dsimp only [gain,B]
      simp only [mul_pow]
      ring
    _ ≤ (gain*B)*(Γ*Real.exp (-(c/2)*‖y‖^2)) :=
      mul_le_mul_of_nonneg_left absorb (mul_nonneg hg hB)
    _ ≤ _ := by
      change gain*B*(Γ*Real.exp (-(c/2)*‖y‖^2))≤gain*(1+B*Γ)*Real.exp (-(c/2)*‖y‖^2)
      nlinarith [mul_nonneg hg (Real.exp_pos (-(c/2)*‖y‖^2)).le]

variable {Θ V P : Type*} [MeasurableSpace Θ] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [TopologicalSpace P]
open PhysicalSiteSampling

/-- All three readings are taken from the same physical finite covector.
The inputs about its coefficient list are the coefficient equations and
the polynomial observation jets on the normalized material menu. The
Christoffel array and principal symbol estimates are produced here. -/
theorem exists_lattice_physical_stress_price (W : Set X) (hw : IsCompact W)
    (K : Set P) (hk : IsCompact K) (H : P → Matrix (Fin n) (Fin n) ℂ) (ξ : P → StrongDual ℝ X)
    (hH : ∀ i j,ContinuousOn (fun p => H p i j) K) (hξ : ContinuousOn ξ K)
    (symm : ∀ p∈K,(H p).transpose=H p) (pos : ∀ p∈K,(phaseImaginaryWeight (H p)).PosDef)
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X) (G : X → E (criticalDim n)) (rows : X → κ → S₀)
    (O K₀ : Set X) (op : IsOpen O) (compact : IsCompact K₀) (inside : K₀⊆O)
    (g : ContDiffOn ℝ ∞ G O) (imm : ∀ y∈O,Function.Injective (fderiv ℝ G y))
    (rr : ∀ a,ContDiffOn ℝ ∞ (fun y => rows y a) O)
    (J s : ℕ) (m F₀ : ℝ) (hm : 0<m) (hF₀ : 0≤F₀) :
    ∃ C > (0:ℝ),∀ (r d v b : Pos),(r:ℝ)≤d → (d:ℝ)≤b → (b:ℝ)≤1 → (v:ℝ)≤(d:ℝ)^2 →
      ∀ S : Finset Ix,(∀ i∈S,physicalLatticeSite (r:ℝ) i∈W) →
      ∀ (N : ℕ) («D» : PhysicalSiteSampling Θ V S N) (key : ↥S → Θ → P),
      let p := fun i a => key i ((«D».rule i).node a)
      (∀ i a,p i a∈K) → ∀ (χ : X → ℝ) (t : X → ℝ≥0) (L : ℝ),0≤L →
      (∀ i,«D».centerPrice r χ t i≤L) → ∀ x∈O,
      let z : ↥S → X := fun i => center r i
      let Y := fun i => primaryNormalized m (z i) d x
      (∀ i τ,τ∈Icc (0:ℝ) 1 → z i+(τ*(d:ℝ)*(Real.sqrt (2*m))⁻¹) • Y i∈K₀) →
      ∀ vs : ↥S → Fin N → List Col,(∀ i a,(vs i a).length=s+1) →
      (∀ i a,CoefficientsVanish ((physicalStressArrays j G rows (ξ (p i a))).operators m (H (p i a)) (z i)) (vs i a)) →
      (∀ i a,PrimaryColumnJets J m (H (p i a)) (Y i) b (vs i a) (F₀*(1+‖Y i‖)^(3*s+1))) →
      ∀ e : κ,
      let cv := fun i a => finitePrimaryCovector m (H (p i a)) (ξ (p i a)) (z i) d (vs i a)
      let fee := (L*Real.sqrt N*C)*((d:ℝ)^2*((d:ℝ)/(b:ℝ))^s*(d:ℝ))*((d:ℝ)/(r:ℝ))^((n:ℝ)/2)
      ForcingJet J v O {x} («D».field r d χ t (fun i a y => complexCovectorStress j G (cv i a) y (rows y e))) fee ∧
      ForcingJet J v O {x} («D».field r d χ t (fun i a y => homogeneousStress j G (primaryRealPart (cv i a)) y (rows y e))) fee ∧
      ForcingJet J v O {x} («D».field r d χ t (fun i a y => homogeneousStress j G (primaryImagPart (cv i a)) y (rows y e))) fee := by
  obtain ⟨A,hA,c,hc,material⟩ := exists_primary_carrier_material_prices K hk H ξ hH hξ symm pos
  obtain ⟨C₀,hC₀,segment⟩ := exists_uniform_physical_symbol_segments j G rows O K₀ op compact inside g imm rr
    J s A (zero_le_one.trans hA)
  obtain ⟨C,hC,arrays⟩ := exists_primary_array_price n J κ
  obtain ⟨U,hU,absorb⟩ := exists_physical_stress_gaussian_price (n:=n) J s m A c C C₀ F₀ hA hc hC.le hC₀ hF₀
  obtain ⟨M,hM,gauss⟩ := exists_compact_physical_gaussian_mass W hw (c/2) (half_pos hc)
  refine ⟨U*M,mul_pos hU hM,?_⟩
  intro r d v b rd db b1 fast S hit N «D» key p label χ t L hL centerCap x hx z Y tracks vs len cancel column e cv fee
  let gain := (d:ℝ)^2*((d:ℝ)/(b:ℝ))^s*(d:ℝ)
  have hd : 0<(d:ℝ) := d.property
  have hb : 0<(b:ℝ) := b.property
  have hgain : 0≤gain := by dsimp only [gain]; positivity
  let B := fun i : ↥S => gain*U*Real.exp (-(c/2)*‖siteOffset d x (z i)‖^2)
  have each (i : ↥S) (a : Fin N) : PhysicalStressRowJets j G (cv i a) (fun y => rows y e) J v O x (B i) := by
    let «π» := p i a
    let T := physicalStressArrays j G rows (ξ «π»)
    let F := F₀*(1+‖Y i‖)^(3*s+1)
    have f0 : 0≤F := by dsimp [F]; positivity
    have info := material «π» (label i a)
    have ξA : ‖ξ «π»‖≤A := by linarith [info.1,norm_nonneg (primaryHessian (H «π»))]
    have body := arrays s m (H «π») (ξ «π») (z i) x v d b hm (symm «π» (label i a)) (db.trans b1) db fast O op T
      (physicalStressArrays_regular j G rows (ξ «π») O op g imm rr) C₀ F hC₀ f0 (vs i a)
      (len i a) (cancel i a) (fun τ ht => inside (tracks i τ ht))
      (segment (ξ «π») ξA m (z i) (Y i) d b b1 (tracks i)) (column i a) e
    apply physicalStressRowJets_of_complex _ _ _ _ _ _ _ _ op hx _
    rw [physicalStress_eq_modulated j G rows m (H «π») (ξ «π») (z i) d hm hd (symm «π» (label i a)) (vs i a) e]
    exact body.increase (absorb (H «π») (ξ «π») info.1 info.2 (z i) x d v b (db.trans b1) fast)
  have serve {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
      (f : ↥S → Fin N → X → E') (each : ∀ i a,ForcingJet J v O {x} (f i a) (B i)) :
      ForcingJet J v O {x} («D».field r d χ t f) fee := by
    have exactPrice := «D».field_jet J v r d χ t f O op x hx (fun i _ => B i) each
    apply exactPrice.increase
    have bound := «D».gaussian_sum_price r d χ t x (c/2) L (gain*U) M hL
      (mul_nonneg hgain hU.le) centerCap (gauss r d rd (db.trans b1) x S hit) (fun i _ => B i)
      (fun _ _ => le_rfl)
    apply bound.trans_eq
    dsimp only [fee,gain]
    ring
  exact ⟨serve _ (fun i a => (each i a).full),serve _ (fun i a => (each i a).realPart),
    serve _ (fun i a => (each i a).imagPart)⟩

end PhysicalStress

section GridExponents

/-- Mesh and width refer to the same physical lattice. At this exact
mesh the cost from the linear square root is a negative power of h. -/
theorem spatial_root_loss_at_mesh (n : ℕ) (r d : Pos) {h : ℝ} (hh : 0<h) (δ : ℝ)
    (mesh : (r:ℝ)=(d:ℝ)*h^δ) :
    ((d:ℝ)/(r:ℝ))^((n:ℝ)/2)=h^(-((n:ℝ)*δ/2)) := by
  have ratio : (d:ℝ)/(r:ℝ)=(h^δ)⁻¹ := by
    rw [mesh]
    field_simp [d.property.ne',(Real.rpow_pos_of_pos hh δ).ne']
  rw [ratio,←Real.rpow_neg hh.le,←Real.rpow_mul hh.le]
  congr 1
  ring

/-- The finite depth is purchased before the width. All coefficients
in the physical budget keep the original h, d, b and center spacing.
A further nonnegative loss may be spent by the same reserve. -/
theorem lattice_transport_at_native_depth (n block : ℕ) (r d b : Pos) {h δ extra target : ℝ}
    (hh : 0<h) (small : h≤1) (mesh : (r:ℝ)=(d:ℝ)*h^δ)
    (gap : (d:ℝ)/(b:ℝ)≤h^(physicalFeedbackMargin block)) (reserve : target+((n:ℝ)*δ/2+extra)≤4) :
    h^(-extra)*((d:ℝ)/(r:ℝ))^((n:ℝ)/2)*
        ((d:ℝ)^2*((d:ℝ)/(b:ℝ))^(nativeGridFeedbackDepth n block+1)) ≤ (d:ℝ)^2*h^target := by
  rw [spatial_root_loss_at_mesh n r d hh δ mesh,←Real.rpow_add hh]
  change h^(-extra+-((n:ℝ)*δ/2))*_≤_
  rw [show -extra+-((n:ℝ)*δ/2)= -((n:ℝ)*δ/2+extra) by ring]
  exact native_transport_after_spatial_loss n block hh small (sq_nonneg _) d.property.le b.property gap reserve

/-- Requested additional transport accuracy raises only the finite
depth. The spatial exponent and ambient dimension are unchanged. -/
theorem exists_lattice_transport_order (n : ℕ) {δ extra target γ : ℝ} (positive : 0<γ) (base : ℕ) :
    ∃ s : ℕ,base≤s ∧ ∀ (r d b : Pos) {h : ℝ},0<h → h≤1 → (r:ℝ)=(d:ℝ)*h^δ →
      (d:ℝ)/(b:ℝ)≤h^γ →
      h^(-extra)*((d:ℝ)/(r:ℝ))^((n:ℝ)/2)*((d:ℝ)^2*((d:ℝ)/(b:ℝ))^s)≤(d:ℝ)^2*h^target := by
  obtain ⟨k,hk⟩ := exists_nat_ge ((target+extra+(n:ℝ)*δ/2)/γ)
  let s := max base k
  have cover : target+extra+(n:ℝ)*δ/2≤γ*(s:ℝ) := by
    have grow : (k:ℝ)≤(s:ℝ) := by exact_mod_cast le_max_right base k
    have enough := (div_le_iff₀ positive).mp (hk.trans grow)
    linarith
  refine ⟨s,le_max_left _ _,?_⟩
  intro r d b h hh small mesh gap
  have pow : ((d:ℝ)/(b:ℝ))^s ≤ h^(target+extra+(n:ℝ)*δ/2) := calc
    _ ≤ (h^γ)^s := pow_le_pow_left₀ (div_nonneg d.property.le b.property.le) gap _
    _ = h^(γ*(s:ℝ)) := (Real.rpow_mul_natCast hh.le _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hh small cover
  rw [spatial_root_loss_at_mesh n r d hh δ mesh]
  have absorb : h^(-extra)*h^(-((n:ℝ)*δ/2))*h^(target+extra+(n:ℝ)*δ/2)=h^target := by
    rw [←Real.rpow_add hh,←Real.rpow_add hh]
    congr 1
    ring
  calc
    _ ≤ h^(-extra)*h^(-((n:ℝ)*δ/2))*((d:ℝ)^2*h^(target+extra+(n:ℝ)*δ/2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pow (sq_nonneg _))
        (mul_nonneg (Real.rpow_nonneg hh.le _) (Real.rpow_nonneg hh.le _))
    _ = _ := by rw [←absorb]; ring

/-- The reciprocal separation of two centers is available from spare
decay in their native offsets, also for coinciding centers. -/
theorem physical_site_separation (d : Pos) (x z z' : X) (k : ℕ) :
    (1+‖siteOffset d z z'‖)^k≤(1+‖siteOffset d x z‖)^k*(1+‖siteOffset d x z'‖)^k := by
  have sep : siteOffset d z z'=siteOffset d x z'-siteOffset d x z := by
    unfold siteOffset
    rw [←smul_sub]
    congr 1
    abel
  have triangle := norm_sub_le (siteOffset d x z') (siteOffset d x z)
  rw [←sep] at triangle
  rw [←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [mul_nonneg (norm_nonneg (siteOffset d x z)) (norm_nonneg (siteOffset d x z'))]

end GridExponents
end CriticalEmbedding.Endpoint
end
