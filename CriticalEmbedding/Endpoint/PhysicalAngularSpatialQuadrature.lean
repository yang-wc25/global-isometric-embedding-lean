import CriticalEmbedding.Endpoint.SpatialPrimaryQuadrature

/-!
# Fixed-center angular sampling and spatial quadrature

At a fixed physical center the selected angular nodes and their corrected
positive weights are constants in the observation derivative. The spatial
quadrature then acts on the smooth angular integral. The mass of the
polynomial Gaussian over arbitrary selected centers is purchased on an
early compact support and uses no cardinality of the lattice.
-/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology Classical InnerProductSpace NNReal
namespace CriticalEmbedding.Endpoint
open Convergence Convergence.Smoothing GaussianPrimary

variable {n : ℕ}
local notation "X" => E n
local notation "Ix" => Fin n → ℤ
local notation "Pos" => {r : ℝ // 0<r}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

/-- A smooth envelope equal to one on the complete early center body. -/
private theorem compactCenter_plateau (K : Set X) (compact : IsCompact K) :
    ∃ η : ContDiffBump (0:X),∀ z∈K,η z=1 := by
  obtain ⟨R,all⟩ := compact.exists_bound_of_continuousOn (f:=id) continuous_id.continuousOn
  let η : ContDiffBump (0:X) := ⟨|R|+1,|R|+2,by positivity,by linarith⟩
  refine ⟨η,?_⟩
  intro z hz
  apply (η.eventuallyEq_one_of_mem_ball _).eq_of_nhds
  rw [Metric.mem_ball,dist_zero_right]
  change ‖z‖ < |R|+1
  exact ((show ‖z‖ ≤ R from all z hz).trans (le_abs_self R)).trans_lt
    (lt_add_of_pos_right _ zero_lt_one)

/-- All actual joint derivatives of a Gaussian multiplied by the early
compact center plateau have a common integrable Gaussian envelope. -/
private theorem plateau_gaussian_jets (η : ContDiffBump (0:X)) {c : ℝ} (hc : 0<c) (j : ℕ) :
    let H := fun p : X × X => η p.1*Real.exp (-c*‖p.2‖^2)
    ContDiff ℝ ∞ H ∧ ∃ A ≥ (0:ℝ),∀ z y,∀ k≤j,
      ‖iteratedFDeriv ℝ k H (z,y)‖≤A*Real.exp (-(c/2)*‖y‖^2) := by
  intro H
  let amp := fun _ : X × X => (1:ℝ)
  let Q := fun p : X × X => c*inner ℝ p.2 p.2
  have offset : Function.HasTemperateGrowth (fun p : X × X => p.2) :=
    (ContinuousLinearMap.snd ℝ X X).hasTemperateGrowth
  have sg : Function.HasTemperateGrowth Q :=
    (Function.HasTemperateGrowth.const c).mul ((innerSL ℝ).bilinear_hasTemperateGrowth offset offset)
  have sa : Function.HasTemperateGrowth amp := Function.HasTemperateGrowth.const 1
  let F := fun p : X × X => amp p*Real.exp (-(Q p))
  have sf : ContDiff ℝ ∞ F := sa.1.mul sg.1.neg.exp
  have equal : H=fun p : X × X => η p.1 • F p := by
    funext p
    simp only [H,F,amp,Q,real_inner_self_eq_norm_sq,one_mul,neg_mul,smul_eq_mul]
  obtain ⟨B,hB,raw⟩ := gaussian_mixed_moment amp Q sa sg (tsupport (η : X → ℝ)) η.hasCompactSupport hc
    (fun z _ y => by simp [Q,real_inner_self_eq_norm_sq]) j 0
  obtain ⟨C,hC,cut⟩ := exists_center_cutoff_product_price (B:=ℝ) (η : X → ℝ) η.hasCompactSupport η.contDiff j
  rw [equal]
  refine ⟨(η.contDiff.comp contDiff_fst).smul sf,C*B,mul_nonneg hC hB.le,?_⟩
  have pay (z : X) (hz : z∈tsupport (η : X → ℝ)) (y : X) (k : ℕ) (hk : k≤j) :
      ‖iteratedFDeriv ℝ k F (z,y)‖≤B*Real.exp (-(c/2)*‖y‖^2) := by
    simpa only [F,pow_zero,one_mul] using raw z hz y k hk
  intro z y k hk
  exact (cut F sf _ (fun y => mul_nonneg hB.le (Real.exp_pos _).le) pay z y k hk).trans_eq (mul_assoc C B _).symm

/-- Uniform scaled mass of any finite subset of native sites with
centers in K. The price precedes the grid, offset, width, and subset.
The auxiliary plateau is used only in the proof of the inequality. -/
theorem exists_compact_physical_gaussian_mass (K : Set X) (compact : IsCompact K) (c : ℝ) (hc : 0<c) :
    ∃ M > (0:ℝ),∀ r d : Pos,(r:ℝ)≤d → (d:ℝ)≤1 → ∀ x : X,∀ S : Finset Ix,
    (∀ i∈S,physicalLatticeSite (r:ℝ) i∈K) →
    ((r:ℝ)/(d:ℝ))^n*(∑ i ∈ S,Real.exp (-c*‖siteOffset d x (physicalLatticeSite (r:ℝ) i)‖^2))≤M := by
  obtain ⟨η,hη⟩ := compactCenter_plateau K compact
  let L := tsupport (η : X → ℝ)
  have hL : IsCompact L := η.hasCompactSupport
  let H := fun p : X × X => η p.1*Real.exp (-c*‖p.2‖^2)
  obtain ⟨smooth,A,hA,rows⟩ := plateau_gaussian_jets η hc (0+0+n+1)
  obtain ⟨C,hC,all⟩ := exists_physicalLattice_mixed_price.{0} n 0
  let g := fun y : X => A*Real.exp (-(c/2)*‖y‖^2)
  let integral₀ := ∫ y : X, Real.exp (-c*‖y‖^2)
  let error := C*((0+n+1+1:ℕ):ℝ)*(∫ y,g y)
  have i0 : 0≤ integral₀ := integral_nonneg (fun _ => (Real.exp_pos _).le)
  have e0 : 0≤error := mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg _))
    (integral_nonneg (fun y => mul_nonneg hA (Real.exp_pos _).le))
  refine ⟨1+integral₀+error,by linarith,?_⟩
  intro r d small d1 x S selected
  let sites := physicalLatticeSites L hL r
  let z := physicalLatticeSite (n:=n) (r:ℝ)
  let value := fun i : Ix => Real.exp (-c*‖siteOffset d x (z i)‖^2)
  have cover : S ⊆ sites := by
    intro i hi
    apply (mem_physicalLatticeSites L hL r i).mpr
    apply subset_tsupport (η : X → ℝ)
    change η (z i)≠0
    rw [hη _ (selected i hi)]
    exact one_ne_zero
  have finite : (∑ i ∈ S,value i)≤∑ i ∈ sites,H (z i,siteOffset d x (z i)) := by
    calc
      _ = ∑ i ∈ S,H (z i,siteOffset d x (z i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        have plateau : η (z i) = 1 := hη (z i) (selected i hi)
        simp only [H,plateau,one_mul,value]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg cover (fun i _ _ => mul_nonneg η.nonneg (Real.exp_pos _).le)
  have off (z : X) (hz : z∉L) (y : X) : H (z,y)=0 := by simp [H,image_eq_zero_of_notMem_tsupport hz]
  have bound := all L hL r ℝ H smooth off 0 g ((integrable_floor_gaussian n (half_pos hc)).const_mul A) rows
    d small d1 1 zero_le_one 0 (by omega) x
  simp only [pow_zero,one_mul,mul_one,norm_iteratedFDeriv_zero] at bound
  change ‖physicalLatticeError sites r d H x‖≤error at bound
  have total : (∫ y : X,shiftedBanachSource H d x y)≤ integral₀ := by
    refine integral_mono_of_nonneg ?_ (integrable_floor_gaussian n hc) ?_
    · exact ae_of_all _ fun _ => mul_nonneg η.nonneg (Real.exp_pos _).le
    · exact ae_of_all _ fun _ => mul_le_of_le_one_left (Real.exp_pos _).le η.le_one
  rw [shiftedBanachSource_original_volume H d.property] at total
  have upper := (le_abs_self (physicalLatticeError sites r d H x)).trans (by simpa only [Real.norm_eq_abs] using bound)
  change ((r:ℝ)/(d:ℝ))^n*(∑ i ∈ sites,H (z i,siteOffset d x (z i)))-
    ((d:ℝ)^n)⁻¹*(∫ q : X,H (q,siteOffset d x q))≤error at upper
  change ((d:ℝ)^n)⁻¹*(∫ q : X,H (q,siteOffset d x q))≤ integral₀ at total
  apply (mul_le_mul_of_nonneg_left finite (pow_nonneg (div_nonneg r.property.le d.property.le) _)).trans
  linarith

section FixedSite
variable {σ B Θ : Type*} [Fintype σ] [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
local notation "Ang" => EuclideanSpace ℝ σ
local notation "Wide" => (Ang × X) × X

/-- First take the complete offset derivative at a fixed native center
and fixed broad angular mark. -/
def angularSiteJet (F : Wide → B) (k : ℕ) (p : Wide) : X [×k]→L[ℝ] B :=
  iteratedFDeriv ℝ k (fun y => F (p.1,y)) p.2

theorem angularSiteJet_smooth (F : Wide → B) (sf : ContDiff ℝ ∞ F) (k : ℕ) :
    ContDiff ℝ ∞ (angularSiteJet F k) := spatial_slice_jet_smooth F sf k

/-- Applying all k observer slots and j angular slots costs at most the
single operator norm of the joint derivative of order j+k. -/
theorem angularSiteJet_broad_bound (F : Wide → B) (sf : ContDiff ℝ ∞ F)
    (k j : ℕ) (z y : X) (a : Ang) :
    ‖iteratedFDeriv ℝ j (fun q => angularSiteJet F k ((q,z),y)) a‖ ≤
      ‖iteratedFDeriv ℝ (j+k) F ((a,z),y)‖ := by
  let A := ((ContinuousLinearMap.id ℝ Ang).prod (0 : Ang →L[ℝ] X)).prod (0 : Ang →L[ℝ] X)
  let Y := ContinuousLinearMap.inr ℝ (Ang × X) X
  let T : (Wide [×k]→L[ℝ] B) →L[ℝ] (X [×k]→L[ℝ] B) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin k => Y)
  have nA : ‖A‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    change ‖((u,(0:X)),(0:X))‖≤1*‖u‖
    simp [Prod.norm_def]
  have nY : ‖Y‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    change ‖((0:Ang × X),u)‖≤1*‖u‖
    simp [Prod.norm_def]
  have nT : ‖T‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    have h := f.norm_compContinuousLinearMap_le (fun _ : Fin k => Y)
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
    exact h.trans (by rw [one_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) nY))
  have sliced : angularSiteJet F k=T ∘ iteratedFDeriv ℝ k F := by
    funext p
    let b : Wide := (p.1,0)
    have add (u : X) : b+Y u=(p.1,u) := by simp [b,Y]
    have h := material_affine_slice_jet F sf b Y p.2 k
    simp only [add,Prod.mk.eta] at h
    exact h
  let b : Wide := ((0,z),y)
  have add (q : Ang) : b+A q=((q,z),y) := by simp [b,A]
  have h := material_affine_slice_bound (angularSiteJet F k) (angularSiteJet_smooth F sf k) b A nA a j
  simp only [add] at h
  apply h.trans
  rw [sliced]
  apply (T.norm_iteratedFDeriv_comp_left (sf.iteratedFDeriv_right (i:=k) (m:=∞) (by simp)).contDiffAt (by simp)).trans
  rw [material_jet_tower_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) nT

private def angularSiteObservation (F : Wide → B) (sf : ContDiff ℝ ∞ F) (z : X)
    (key : Θ → Ang) (ck : Continuous key) (k : ℕ) : NativeMeanObservation Θ X B k where
  domain := univ
  openDomain := isOpen_univ
  window := ∅
  compact := isCompact_empty
  inside := empty_subset _
  field := fun θ y => F ((key θ,z),y)
  regular := fun _ => (sf.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
  joint := fun q _ => ((angularSiteJet_smooth F sf q).continuous.comp
    (((ck.comp continuous_snd).prodMk continuous_const).prodMk continuous_fst)).continuousOn

/-- Read the fixed center before differentiating the original angular
law. The Jacobian and any signed intensity in F remain inside this law. -/
theorem angularIntegral_fixed_site_jet (μ : Measure Θ) [IsFiniteMeasure μ] (key : Θ → Ang) (ck : Continuous key)
    (F : Wide → B) (sf : ContDiff ℝ ∞ F) (k : ℕ) (z y : X) :
    frozenSiteTensor (angularIntegral μ key F) k (z,y)=∫ θ,angularSiteJet F k ((key θ,z),y) ∂μ :=
  (angularSiteObservation F sf z key ck k).mean_jet μ k (by omega) (mem_univ y)

/-- The sampled and continuous operators in original spatial
coordinates. Rules exist only on the finite set of selected centers. -/
def angularSiteSample {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {μ : Measure Θ}
    {φ : Θ → V} {N : ℕ} (S : Finset Ix) (r d : ℝ)
    (R : ∀ i : ↥S, PositiveMomentRule μ φ N) (key : Θ → Ang) (χ : X → ℝ)
    (F : Wide → B) (x : X) : B :=
  (r/d)^n • (∑ i : ↥S,let z := physicalLatticeSite r i.val
    χ z • ∑ l, (R i).weight l • F ((key ((R i).node l),z),siteOffset d x z))

def angularSiteContinuum (μ : Measure Θ) (key : Θ → Ang) (χ : X → ℝ) (F : Wide → B) (d : ℝ) (x : X) : B :=
  (d^n)⁻¹ • ∫ z : X,χ z • angularIntegral μ key F (z,siteOffset d x z)

/-- Exact physical scaling for the sitewise sum. Sampled nodes and
node-dependent weights are constant throughout this derivative. -/
theorem angularSiteSample_jet {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {μ : Measure Θ}
    {φ : Θ → V} {N : ℕ} (S : Finset Ix) (r : ℝ) (d : Pos)
    (R : ∀ i : ↥S,PositiveMomentRule μ φ N) (key : Θ → Ang) (χ : X → ℝ)
    (F : Wide → B) (sf : ContDiff ℝ ∞ F) (k : ℕ) (x : X) :
    (d:ℝ)^k • iteratedFDeriv ℝ k (angularSiteSample S r d R key χ F) x=
      angularSiteSample S r d R key χ (angularSiteJet F k) x := by
  let z := fun i : ↥S => physicalLatticeSite r i.val
  let g := fun (i : ↥S) (l : Fin N) => fun q : X => F ((key ((R i).node l),z i),siteOffset d q (z i))
  have sg (i : ↥S) (l : Fin N) : ContDiff ℝ ∞ (g i l) :=
    sf.comp (contDiff_const.prodMk ((contDiff_id.sub contDiff_const).const_smul (d:ℝ)⁻¹))
  let h := fun i : ↥S => fun q : X => ∑ l,(R i).weight l • g i l q
  have sh (i : ↥S) : ContDiff ℝ ∞ (h i) := ContDiff.sum (fun l _ => (sg i l).const_smul _)
  have st : ContDiff ℝ ∞ (fun q : X => ∑ i : ↥S,χ (z i) • h i q) :=
    ContDiff.sum (fun i _ => (sh i).const_smul _)
  have each (i : ↥S) (l : Fin N) :
      (d:ℝ)^k • iteratedFDeriv ℝ k (g i l) x=
        angularSiteJet F k ((key ((R i).node l),z i),siteOffset d x (z i)) :=
    frozenSiteTensor_physical (fun p : X × X => F ((key ((R i).node l),p.1),p.2)) d k (z i) x
  change (d:ℝ)^k • iteratedFDeriv ℝ k (fun q => (r/(d:ℝ))^n • ∑ i : ↥S,χ (z i) • h i q) x=_
  rw [iteratedFDeriv_const_smul_apply' (st.contDiffAt.of_le (by simp)),
    iteratedFDeriv_fun_sum_apply (fun i _ => ((sh i).const_smul _).contDiffAt.of_le (by simp)),smul_comm ((d:ℝ)^k),Finset.smul_sum]
  apply congrArg ((r/(d:ℝ))^n • ·)
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_const_smul_apply' ((sh i).contDiffAt.of_le (by simp)),smul_comm ((d:ℝ)^k)]
  apply congrArg (χ (z i) • ·)
  change (d:ℝ)^k • iteratedFDeriv ℝ k (fun q => ∑ l,(R i).weight l • g i l q) x=_
  rw [iteratedFDeriv_fun_sum_apply (fun l _ => ((sg i l).const_smul _).contDiffAt.of_le (by simp)),Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [iteratedFDeriv_const_smul_apply' ((sg i l).contDiffAt.of_le (by simp)),smul_comm ((d:ℝ)^k),each]

def angularSiteMean (μ : Measure Θ) (key : Θ → Ang) (χ : X → ℝ) (F : Wide → B)
    (S : Finset Ix) (r d : ℝ) (x : X) : B :=
  (r/d)^n • ∑ i ∈ S,let z := physicalLatticeSite r i
    χ z • angularIntegral μ key F (z,siteOffset d x z)

private theorem angularSiteMean_smooth (μ : Measure Θ) [IsFiniteMeasure μ] (key : Θ → Ang) (ck : Continuous key)
    (χ : X → ℝ) (F : Wide → B) (sf : ContDiff ℝ ∞ F) (S : Finset Ix) (r d : ℝ) :
    ContDiff ℝ ∞ (angularSiteMean μ key χ F S r d) := by
  have sH := angularIntegral_smooth μ key ck F sf
  apply ContDiff.const_smul
  apply ContDiff.sum
  intro i _
  exact (sH.comp (contDiff_const.prodMk ((contDiff_id.sub contDiff_const).const_smul d⁻¹))).const_smul _

private theorem angularSiteSample_smooth {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {μ : Measure Θ} {φ : Θ → V} {N : ℕ}
    (S : Finset Ix) (r d : ℝ) (R : ∀ i : ↥S,PositiveMomentRule μ φ N)
    (key : Θ → Ang) (χ : X → ℝ) (F : Wide → B) (sf : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (angularSiteSample S r d R key χ F) := by
  apply ContDiff.const_smul
  apply ContDiff.sum
  intro i _
  apply ContDiff.const_smul
  apply ContDiff.sum
  intro l _
  exact (sf.comp (contDiff_const.prodMk ((contDiff_id.sub contDiff_const).const_smul d⁻¹))).const_smul _

theorem angularSiteMean_jet (μ : Measure Θ) [IsFiniteMeasure μ] (key : Θ → Ang) (ck : Continuous key)
    (χ : X → ℝ) (F : Wide → B) (sf : ContDiff ℝ ∞ F) (S : Finset Ix) (r : ℝ) (d : Pos) (k : ℕ) (x : X) :
    (d:ℝ)^k • iteratedFDeriv ℝ k (angularSiteMean μ key χ F S r d) x=
      angularSiteMean μ key χ (angularSiteJet F k) S r d x := by
  let H := angularIntegral μ key F
  have sh := angularIntegral_smooth μ key ck F sf
  let z := physicalLatticeSite (n:=n) r
  let row := fun i : Ix => fun q : X => H (z i,siteOffset d q (z i))
  have smooth (i : Ix) : ContDiff ℝ ∞ (row i) :=
    sh.comp (contDiff_const.prodMk ((contDiff_id.sub contDiff_const).const_smul (d:ℝ)⁻¹))
  have whole : ContDiff ℝ ∞ (fun q : X => ∑ i ∈ S,χ (z i) • row i q) := ContDiff.sum fun i _ => (smooth i).const_smul _
  change (d:ℝ)^k • iteratedFDeriv ℝ k (fun q => (r/(d:ℝ))^n • ∑ i ∈ S,χ (z i) • row i q) x=_
  rw [iteratedFDeriv_const_smul_apply' (whole.contDiffAt.of_le (by simp)),
    iteratedFDeriv_fun_sum_apply (fun i _ => ((smooth i).const_smul _).contDiffAt.of_le (by simp)),
    smul_comm ((d:ℝ)^k),Finset.smul_sum]
  apply congrArg ((r/(d:ℝ))^n • ·)
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_const_smul_apply' ((smooth i).contDiffAt.of_le (by simp)),smul_comm ((d:ℝ)^k)]
  apply congrArg (χ (z i) • ·)
  exact (frozenSiteTensor_physical H d k (z i) x).trans
    (angularIntegral_fixed_site_jet μ key ck F sf k (z i) (siteOffset d x (z i)))

/-- The elementary error in every admitted stratum uses the same full
angular and offset derivative of the complete signed material field. -/
theorem fixedSite_rule_error {μ : Measure Θ} [IsProbabilityMeasure μ] {P N : ℕ}
    (coords : Θ → σ → ℝ) (cc : Continuous coords)
    (R : PositiveMomentRule μ (polynomialMoments (polynomialMomentExponent (σ:=σ) P) coords) N)
    (F : Wide → B) (sf : ContDiff ℝ ∞ F) (k : ℕ) (z y : X) (a : Ang)
    (ρ size M c : ℝ) (hρ : 0≤ρ) (hm : 0≤M) (sizeBound : ∀ θ,‖angularVector coords θ‖≤size)
    (raw : ∀ θ,∀ t ∈ Icc (0:ℝ) 1,
      ‖iteratedFDeriv ℝ (P+1+k) F ((a+t • (ρ • angularVector coords θ),z),y)‖≤M*Real.exp (-c*‖y‖^2)) :
    let key := fun θ => a+ρ • angularVector coords θ
    ‖(∑ l,R.weight l • angularSiteJet F k ((key (R.node l),z),y))-
      angularIntegral μ key (angularSiteJet F k) (z,y)‖≤
      (2*M*size^(P+1)/(P.factorial:ℝ))*ρ^(P+1)*Real.exp (-c*‖y‖^2) := by
  intro key
  let f := fun q => angularSiteJet F k ((q,z),y)
  have sh : ContDiff ℝ ∞ f := (angularSiteJet_smooth F sf k).comp
    ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)
  have h := R.angular_taylor_error cc f (sh.of_le (by simp)) a ρ size (M*Real.exp (-c*‖y‖^2)) hρ
    (mul_nonneg hm (Real.exp_pos _).le) sizeBound (fun θ t ht =>
      (angularSiteJet_broad_bound F sf k (P+1) z y _).trans (raw θ t ht))
  exact h.trans_eq (by rw [mul_pow]; ring)

private theorem sum_rule_error {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {μ : Measure Θ} {φ : Θ → V} {N : ℕ} (sites : Finset Ix)
    (r d : Pos) (R : ∀ i : ↥sites,PositiveMomentRule μ φ N) (key : Θ → Ang)
    (χ : X → ℝ) (F : Wide → B) (x : X) («D» L c M : ℝ) (hD : 0≤«D») (hL : 0≤L)
    (cut : ∀ i∈sites,|χ (physicalLatticeSite (r:ℝ) i)|≤L)
    (gauss : ((r:ℝ)/(d:ℝ))^n*(∑ i ∈ sites,Real.exp (-c*‖siteOffset d x (physicalLatticeSite (r:ℝ) i)‖^2))≤M)
    (each : ∀ i : ↥sites,let z := physicalLatticeSite (r:ℝ) i.val
      let y := siteOffset d x z
      ‖(∑ l,(R i).weight l • F ((key ((R i).node l),z),y))-angularIntegral μ key F (z,y)‖≤
        «D»*Real.exp (-c*‖y‖^2)) :
    ‖angularSiteSample sites r d R key χ F x-angularSiteMean μ key χ F sites r d x‖≤L*«D»*M := by
  let z := physicalLatticeSite (n:=n) (r:ℝ)
  let y := fun i : Ix => siteOffset d x (z i)
  let a := fun i : ↥sites => ∑ l,(R i).weight l • F ((key ((R i).node l),z i.val),y i.val)
  let b := fun i : Ix => angularIntegral μ key F (z i,y i)
  let w := ((r:ℝ)/(d:ℝ))^n
  have hw : 0≤w := pow_nonneg (div_nonneg r.property.le d.property.le) _
  change ‖w • (∑ i : ↥sites,χ (z i.val) • a i)-w • (∑ i ∈ sites,χ (z i) • b i)‖≤_
  rw [← Finset.sum_coe_sort sites (fun i => χ (z i) • b i),← smul_sub,← Finset.sum_sub_distrib,norm_smul,Real.norm_eq_abs,abs_of_nonneg hw]
  calc
    _ ≤ w*∑ i : ↥sites,‖χ (z i.val) • a i-χ (z i.val) • b i.val‖ := mul_le_mul_of_nonneg_left (norm_sum_le ..) hw
    _ ≤ w*∑ i : ↥sites,(L*«D»)*Real.exp (-c*‖y i.val‖^2) := by
      apply mul_le_mul_of_nonneg_left _ hw
      apply Finset.sum_le_sum
      intro i _
      rw [← smul_sub,norm_smul,Real.norm_eq_abs,mul_assoc]
      exact mul_le_mul (cut _ i.property) (each i) (norm_nonneg _) hL
    _ = (L*«D»)*(w*∑ i ∈ sites,Real.exp (-c*‖y i‖^2)) := by
      rw [← Finset.mul_sum,Finset.sum_coe_sort sites (fun i => Real.exp (-c*‖y i‖^2))]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left gauss (mul_nonneg hL hD)

end FixedSite

section JointPrice
variable {σ B Θ : Type*} [Fintype σ] [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
local notation "Ang" => EuclideanSpace ℝ σ
local notation "Wide" => (Ang × X) × X

/-- The same compact angular body contains the actual nodes and all
segments used by Taylor's formula, before shrinking the angular radius. -/
def contractedAngularBody (coords : Θ → σ → ℝ) (a : Ang) (cap : ℝ) : Set Ang :=
  (fun p : ℝ × Θ => a+p.1 • angularVector coords p.2) '' (Icc 0 cap ×ˢ univ)

theorem contractedAngularBody_compact (coords : Θ → σ → ℝ) (cc : Continuous coords) (a : Ang) (cap : ℝ) :
    IsCompact (contractedAngularBody coords a cap) :=
  (isCompact_Icc.prod isCompact_univ).image
    (continuous_const.add (continuous_fst.smul ((angularVector_continuous coords cc).comp continuous_snd)))

private theorem contractedAngularBody_segment (coords : Θ → σ → ℝ) (a : Ang) {cap ρ t : ℝ}
    (hr : ρ∈Icc 0 cap) (ht : t∈Icc (0:ℝ) 1) (θ : Θ) :
    a+t • (ρ • angularVector coords θ)∈contractedAngularBody coords a cap := by
  refine ⟨(t*ρ,θ),⟨⟨mul_nonneg ht.1 hr.1,(mul_le_of_le_one_left hr.1 ht.2).trans hr.2⟩,mem_univ _⟩,?_⟩
  rw [smul_smul]

private theorem angularSiteContinuum_smooth (μ : Measure Θ) [IsFiniteMeasure μ] (key : Θ → Ang) (ck : Continuous key)
    (χ : X → ℝ) (sc : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ) (F : Wide → B) (sf : ContDiff ℝ ∞ F)
    (d : ℝ) : ContDiff ℝ ∞ (angularSiteContinuum μ key χ F d) := by
  let H := angularIntegral μ key F
  let f := fun p : X × X => χ p.1 • H (p.1,siteOffset d p.2 p.1)
  have sh := angularIntegral_smooth μ key ck F sf
  have s : ContDiff ℝ ∞ f := (sc.comp contDiff_fst).smul
    (sh.comp (contDiff_fst.prodMk ((contDiff_snd.sub contDiff_fst).const_smul d⁻¹)))
  have off (z : X) (hz : z∉tsupport χ) (x : X) : f (z,x)=0 := by simp [f,image_eq_zero_of_notMem_tsupport hz]
  exact (compact_center_integral_jet (tsupport χ) compact f s off).1.const_smul _

/-- Apply the angular difference on the fixed finite sites, then the
translated-grid estimate to the smooth exact angular integral. Both
early constants are independent of the sites, rules, late radii, raw
jet amplitude, and observing point. The two errors have their own
precision orders. -/
theorem exists_joint_angular_spatial_price (μ : Measure Θ) [IsProbabilityMeasure μ]
    (coords : Θ → σ → ℝ) (cc : Continuous coords) (a : Ang) (cap : ℝ)
    (χ : X → ℝ) (sc : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (c : ℝ) (hc : 0<c) (P N J : ℕ) :
    ∃ A ≥ (0:ℝ),∃ E ≥ (0:ℝ),∀ (F : Wide → B),ContDiff ℝ ∞ F →
    ∀ M ≥ (0:ℝ),(∀ p∈contractedAngularBody coords a cap,∀ z∈tsupport χ,∀ y,∀ q≤max (P+1+J) (J+N+n+1),
      ‖iteratedFDeriv ℝ q F ((p,z),y)‖≤M*Real.exp (-c*‖y‖^2)) →
    ∀ r : Pos,let sites := physicalLatticeSites (tsupport χ) compact r
    ∀ L : ℕ,∀ R : ∀ i : ↥sites,PositiveMomentRule μ (polynomialMoments (polynomialMomentExponent (σ:=σ) P) coords) L,
    ∀ ρ ∈ Icc (0:ℝ) cap,let key := fun θ => a+ρ • angularVector coords θ
    ∀ d : Pos,(r:ℝ)≤d → (d:ℝ)≤1 → ∀ x : X,∀ k≤J,
    (d:ℝ)^k*‖iteratedFDeriv ℝ k (fun q => angularSiteSample sites r d R key χ F q-
      angularSiteContinuum μ key χ F d q) x‖≤A*M*ρ^(P+1)+E*M*((r:ℝ)/(d:ℝ))^N := by
  let K := tsupport χ
  obtain ⟨«D»,hD,gauss⟩ := exists_compact_physical_gaussian_mass K compact c hc
  obtain ⟨s₀,obs⟩ := isCompact_univ.exists_bound_of_continuousOn
    (angularVector_continuous coords cc).continuousOn
  let size := max 1 s₀
  have hs : 0≤size := zero_le_one.trans (le_max_left ..)
  have sizes (θ : Θ) : ‖angularVector coords θ‖≤size := (obs _ (mem_univ θ)).trans (le_max_right ..)
  obtain ⟨u,uc⟩ := compact.exists_bound_of_continuousOn sc.continuous.continuousOn
  let T := max 1 u
  have hT : 0≤T := zero_le_one.trans (le_max_left ..)
  have scut (z : X) (hz : z∈K) : |χ z|≤T :=
    (show |χ z|≤u by simpa only [Real.norm_eq_abs] using uc z hz).trans (le_max_right ..)
  obtain ⟨C,hC,spatial⟩ := exists_physicalLattice_mixed_price n N
  obtain ⟨b,hb,window⟩ := exists_center_cutoff_product_price (B:=B) χ compact sc (J+N+n+1)
  let A := T*(2*size^(P+1)/(P.factorial:ℝ))*«D»
  let I := ∫ y : X,Real.exp (-c*‖y‖^2)
  let E := C*((N+n+1+1:ℕ):ℝ)*b*I
  have hi : 0≤I := integral_nonneg (fun _ => (Real.exp_pos _).le)
  refine ⟨A,by dsimp [A]; positivity,E,by dsimp [E]; positivity,?_⟩
  intro F sf M hM raw r sites L R ρ hr key d small d₁ x k hk
  let z := physicalLatticeSite (n:=n) (r:ℝ)
  have hit (i : Ix) (h : i∈sites) : z i∈K := (mem_physicalLatticeSites K compact r i).mp h
  have ck : Continuous key := continuous_const.add ((angularVector_continuous coords cc).const_smul ρ)
  have nodes (θ : Θ) : key θ∈contractedAngularBody coords a cap := by
    simpa only [one_smul,key] using contractedAngularBody_segment coords a hr (show (1:ℝ)∈Icc (0:ℝ) 1 by simp) θ
  let H₀ := angularIntegral μ key F
  have sh := angularIntegral_smooth μ key ck F sf
  let H := fun p : X × X => χ p.1 • H₀ p
  have sH : ContDiff ℝ ∞ H := (sc.comp contDiff_fst).smul sh
  have off (z : X) (hz : z∉K) (y : X) : H (z,y)=0 := by simp [H,image_eq_zero_of_notMem_tsupport hz]
  let G := fun y : X => M*Real.exp (-c*‖y‖^2)
  have joint (z : X) (hz : z∈K) (y : X) (j : ℕ) (hj : j≤J+N+n+1) : ‖iteratedFDeriv ℝ j H₀ (z,y)‖≤G y := by
    have h := angularIntegral_jet_price μ key ck F sf (z,y) j
      (ae_of_all _ fun θ => raw _ (nodes θ) z hz y j (hj.trans (le_max_right ..)))
    simpa only [G,probReal_univ,mul_one] using h
  have cut := window H₀ sh G (fun y => mul_nonneg hM (Real.exp_pos _).le) joint
  let Efun := physicalLatticeError sites r d H
  let sample := angularSiteSample sites r d R key χ F
  let mean := angularSiteMean μ key χ F sites r d
  let continuum := angularSiteContinuum μ key χ F d
  have ss := angularSiteSample_smooth sites (r:ℝ) (d:ℝ) R key χ F sf
  have sm := angularSiteMean_smooth μ key ck χ F sf sites (r:ℝ) (d:ℝ)
  have scont := angularSiteContinuum_smooth μ key ck χ sc compact F sf d
  have spatialBound : (d:ℝ)^k*‖iteratedFDeriv ℝ k Efun x‖≤E*M*((r:ℝ)/(d:ℝ))^N := by
    have gInt : Integrable (fun y : X => b*G y) := ((integrable_floor_gaussian n hc).const_mul M).const_mul b
    have result := spatial K compact r B H sH off J (fun y => b*G y) gInt cut d small d₁ d d.property.le k hk x
    rw [div_self d.property.ne',one_pow,one_mul] at result
    apply result.trans_eq
    dsimp only [G,E,I]
    rw [integral_const_mul,integral_const_mul]
    ring
  have sampledBound : (d:ℝ)^k*‖iteratedFDeriv ℝ k sample x-iteratedFDeriv ℝ k mean x‖≤A*M*ρ^(P+1) := by
    let U := (2*M*size^(P+1)/(P.factorial:ℝ))*ρ^(P+1)
    have hu : 0 ≤ U := mul_nonneg
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM) (pow_nonneg hs _)) (Nat.cast_nonneg _))
      (pow_nonneg hr.1 _)
    have g := gauss r d small d₁ x sites hit
    have bySite (i : ↥sites) := fixedSite_rule_error coords cc (R i) F sf k (z i.val) (siteOffset d x (z i.val))
      a ρ size M c hr.1 hM sizes (fun θ t ht => raw _ (contractedAngularBody_segment coords a hr ht θ)
        _ (hit _ i.property) _ _ ((Nat.add_le_add_left hk (P+1)).trans (le_max_left ..)))
    have finite := sum_rule_error sites r d R key χ (angularSiteJet F k) x U T c «D» hu hT
      (fun i hi => scut _ (hit i hi)) g bySite
    have scale : (d:ℝ)^k*‖iteratedFDeriv ℝ k sample x-iteratedFDeriv ℝ k mean x‖=
        ‖(d:ℝ)^k • (iteratedFDeriv ℝ k sample x-iteratedFDeriv ℝ k mean x)‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg d.property.le _)]
    rw [scale,smul_sub,angularSiteSample_jet sites r d R key χ F sf k x,
      angularSiteMean_jet μ key ck χ F sf sites r d k x]
    exact finite.trans_eq (by dsimp only [U,A]; ring)
  have gap : iteratedFDeriv ℝ k Efun x=iteratedFDeriv ℝ k mean x-iteratedFDeriv ℝ k continuum x :=
    iteratedFDeriv_sub_apply (sm.contDiffAt.of_le (by simp)) (scont.contDiffAt.of_le (by simp))
  have total : iteratedFDeriv ℝ k (fun q => sample q-continuum q) x=
      (iteratedFDeriv ℝ k sample x-iteratedFDeriv ℝ k mean x)+iteratedFDeriv ℝ k Efun x := by
    rw [gap,sub_add_sub_cancel]
    exact iteratedFDeriv_sub_apply (ss.contDiffAt.of_le (by simp)) (scont.contDiffAt.of_le (by simp))
  change (d:ℝ)^k*‖iteratedFDeriv ℝ k (fun q => sample q-continuum q) x‖≤_
  rw [total]
  exact ((mul_le_mul_of_nonneg_left (norm_add_le ..) (pow_nonneg d.property.le _)).trans_eq
    (mul_add ..)).trans (add_le_add sampledBound spatialBound)

/-- Put the absolute angular mass back inside the originating center
integral. This identity also holds at mass zero. -/
theorem angularSiteContinuum_original_mass (μ : Measure Θ) [IsFiniteMeasure μ] (key : Θ → Ang)
    (χ : X → ℝ) (F : Wide → B) (d : ℝ) :
    angularSiteContinuum μ key χ F d=fun x => μ.real univ • angularSiteContinuum (samplingProbability μ) key χ F d x := by
  funext x
  let m := μ.real univ
  have row (z : X) : χ z • angularIntegral μ key F (z,siteOffset d x z)=
      m • (χ z • angularIntegral (samplingProbability μ) key F (z,siteOffset d x z)) := by
    have eq := samplingProbability_integral μ (fun θ => F ((key θ,z),siteOffset d x z))
    change χ z • (∫ θ,F ((key θ,z),siteOffset d x z) ∂μ)=_
    rw [← eq,smul_comm (χ z) (μ.real univ)] <;> rfl
  unfold angularSiteContinuum
  simp_rw [row]
  rw [integral_smul,smul_comm ((d^n)⁻¹) m]

/-- Compute the two deterministic constants from the original Hermitian
menu of complex Gaussian positions, its signed tensor reconstruction,
and its actual width coefficient. All later choices of angular nodes
are allowed inside the preselected open strata. The unnormalized
center law and its Jacobian remain the ones of the continuum integral. -/
theorem exists_material_angular_spatial_strata [Nonempty Θ] {I : Type*} [Fintype I]
    (μ : Measure Θ) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (coords : Θ → σ → ℝ) (cc : Continuous coords) (lo hi : σ → ℝ) (order : ∀ j,lo j<hi j)
    (box : Set.pi univ (fun j => Ioo (lo j) (hi j))⊆Set.range coords)
    (a : Ang) (cap : ℝ) (χ : X → ℝ) (sc : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (menu : GrowingPrimaryMenu I (Ang × (ℝ × X)) n)
    (plateau : ∀ y : X,‖y‖<1 → menu.cutoff y=1)
    (realized : ∀ p∈contractedAngularBody coords a cap,∀ z∈tsupport χ,(p,((0:ℝ),z))∈menu.parameters)
    (T : (Fin n × Fin n → ℝ) →L[ℝ] B) (j P N J : ℕ) :
    let F := materialWidthCoefficient j (gaussianTensorRead T menu)
    ∃ Cθ ≥ (0:ℝ),∃ Cz ≥ (0:ℝ),∃ (L : ℕ) (_ : 0<L) (stratum : Fin L → Set Θ),
    (∀ l,IsOpen (stratum l) ∧ (stratum l).Nonempty) ∧
    ∀ r : Pos,let sites := physicalLatticeSites (tsupport χ) compact r
    ∀ node : ↥sites → Fin L → Θ,(∀ i l,node i l∈stratum l) →
    ∃ R : ∀ i : ↥sites,PositiveMomentRule (samplingProbability μ)
      (polynomialMoments (polynomialMomentExponent (σ:=σ) P) coords) L,
      (∀ i,(R i).node=node i) ∧ (∀ i,∑ l,μ.real univ*(R i).weight l=μ.real univ) ∧
      ∀ ρ ∈ Icc (0:ℝ) cap,let key := fun θ => a+ρ • angularVector coords θ
      ∀ d : Pos,(r:ℝ)≤d → (d:ℝ)≤1 → ∀ x : X,∀ k≤J,
      (d:ℝ)^k*‖iteratedFDeriv ℝ k (fun q => μ.real univ • angularSiteSample sites r d R key χ F q-
        angularSiteContinuum μ key χ F d q) x‖≤Cθ*ρ^(P+1)+Cz*((r:ℝ)/(d:ℝ))^N := by
  intro F
  have nz : μ univ ≠ 0 := isOpen_univ.measure_ne_zero μ univ_nonempty
  let ν := samplingProbability μ
  letI : IsProbabilityMeasure ν := samplingProbability_univ μ nz
  letI : ν.IsOpenPosMeasure := samplingProbability_openPos μ
  let c := menu.dampingFloor/2
  let grade := max (P+1+J) (J+N+n+1)
  obtain ⟨A,hA,E,hE,buy⟩ := exists_joint_angular_spatial_price (B:=B) ν coords cc a cap χ sc compact c
    (half_pos menu.positive) P N J
  obtain ⟨C,hC,raw⟩ := gaussianTensorRead_price T menu plateau (grade+j)
  let scale := ‖widthCoefficientMap (P:=Ang) (n:=n) (B:=B) j‖
  let M := scale*C
  have hM : 0≤M := mul_nonneg (norm_nonneg (widthCoefficientMap (P:=Ang) (n:=n) (B:=B) j)) hC
  have sfull := gaussianTensorRead_smooth T menu
  have sf := materialWidthCoefficient_smooth j (gaussianTensorRead T menu) sfull
  have mixed (p : Ang) (hp : p∈contractedAngularBody coords a cap) (z : X) (hz : z∈tsupport χ)
      (y : X) (q : ℕ) (hq : q≤grade) :
      ‖iteratedFDeriv ℝ q F ((p,z),y)‖≤M*Real.exp (-c*‖y‖^2) := by
    apply (materialWidthCoefficient_price j q (gaussianTensorRead T menu) sfull _).trans
    have h := raw (p,((0:ℝ),z)) (realized p hp z hz) y (q+j) (Nat.add_le_add_right hq j)
    have nonnegative : 0 ≤ scale := norm_nonneg (widthCoefficientMap (P:=Ang) (n:=n) (B:=B) j)
    exact (mul_le_mul_of_nonneg_left h nonnegative).trans_eq (mul_assoc scale C _).symm
  obtain ⟨L,hL,center,stratum,chosen,rules⟩ := exists_fixed_polynomial_strata ν coords cc lo hi order box P
  let mass := μ.real univ
  have hm : 0≤mass := measureReal_nonneg
  refine ⟨mass*(A*M),mul_nonneg hm (mul_nonneg hA hM),mass*(E*M),mul_nonneg hm (mul_nonneg hE hM),
    L,hL,stratum,fun l => ⟨(chosen l).1,⟨center l,(chosen l).2⟩⟩,?_⟩
  intro r sites node admitted
  choose R names rank using fun i : ↥sites => rules (node i) (admitted i)
  refine ⟨R,names,fun i => by rw [← Finset.mul_sum,(R i).total,mul_one],?_⟩
  intro ρ hr key d small d1 x k hk
  have b := buy F sf M hM mixed r L R ρ hr d small d1 x k hk
  have ck : Continuous key := continuous_const.add ((angularVector_continuous coords cc).const_smul ρ)
  let sample := angularSiteSample sites r d R key χ F
  let continuum := angularSiteContinuum ν key χ F d
  have smooth := (angularSiteSample_smooth sites (r:ℝ) (d:ℝ) R key χ F sf).sub
    (angularSiteContinuum_smooth ν key ck χ sc compact F sf d)
  have eq : (fun q => mass • sample q-angularSiteContinuum μ key χ F d q)=
      (fun q => mass • (sample q-continuum q)) := by
    rw [angularSiteContinuum_original_mass μ key χ F d]
    funext q
    rw [smul_sub]
  change (d:ℝ)^k*‖iteratedFDeriv ℝ k (fun q => mass • sample q-angularSiteContinuum μ key χ F d q) x‖≤_
  rw [eq,iteratedFDeriv_const_smul_apply' (smooth.contDiffAt.of_le (by simp)),norm_smul,Real.norm_eq_abs,abs_of_nonneg hm,
    mul_left_comm]
  exact (mul_le_mul_of_nonneg_left b hm).trans_eq (by ring)

/-- Substitute the physical mesh r=d*h^δ and normalized angular radius
rS*h^σ. The two powers survive independently with their original
material constants. -/
theorem angular_spatial_rate_at_mesh (P N : ℕ) (A E rS : ℝ) (d : Pos) {h : ℝ} (hh : 0<h)
    (σ δ : ℝ) :
    A*(rS*h^σ)^(P+1)+E*(((d:ℝ)*h^δ)/(d:ℝ))^N =
    (A*rS^(P+1))*h^(((P+1:ℕ):ℝ)*σ)+E*h^((N:ℝ)*δ) := by
  have ratio : ((d:ℝ)*h^δ)/(d:ℝ)=h^δ := by field_simp [d.property.ne']
  rw [ratio,mul_pow,angular_taylor_rpow hh.le,← Real.rpow_mul_natCast hh.le δ N,mul_comm δ (N:ℝ)]
  ring

end JointPrice

section NativeSource
variable {«ι» M Ω Θ σ : Type*} {S : Type} [Fintype «ι»] [Fintype σ] [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [MeasurableSpace Ω]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
local notation "Ang" => EuclideanSpace ℝ σ
local notation "Phase" => ℝ × X
local notation "Par" => Ang × Phase
local notation "V" => E (criticalDim n)
local notation "Cov" => StrongDual ℝ S
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open CriticalEmbedding.Phase1
variable {k : ℕ} {site : (MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)} {i : «ι»} {σ₀ : ℝ} {f : M → (E (criticalDim n))} {«D» : NormalMeanChart S k f (site.chart i) σ₀}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Ω}
  {G : CenteredGaussianMenu Ω n} {K₀ W₀ : Set (E n)} {radius : ℝ → ℝ}
  {plan : GaussianSourcePlan G site i K₀ W₀ radius} {data : GaussianSourceMeasure A}
  {polar : GaussianSourcePlan.EnergyAgreement plan data} {order : ℕ} {vanish : Tendsto radius (𝓝[>] (0:ℝ)) (𝓝 0)}
  {t : MeanIntensityField A} {μ : Measure Θ} {key : Θ → (EuclideanSpace ℝ σ)}
  {m : (EuclideanSpace ℝ σ × (ℝ × E n)) → PolynomialMark (Fin G.size) n (criticalDim n)} {density : (EuclideanSpace ℝ σ × (ℝ × E n)) → ℝ}
  {O : Set (ℝ × E n)}

namespace GaussianSourcePlan

/-- A single conull set of marks at each center identifies all width
orders and all offsets there. This comes from the two original germ
identities, before observation derivatives or moment sampling. -/
theorem native_mark_coefficients_ae (sm : PolynomialMarkSmooth m) (sd : ContDiff ℝ ∞ density)
    (body : Set Par) (compact : IsCompact body) (c : ℝ) (hc : 0<c)
    (floor : ∀ p∈body,∀ y : X,c*‖y‖^2≤(m p).damping y y)
    (op : IsOpen O) (U : AngularMaterialRealization plan data polar order vanish t μ key m density O)
    (z : X) (hz : ((0:ℝ),z)∈O) :
    let L := plan.materialFromEnergy data polar order vanish
    let T := data.transport.symm.toContinuousLinearMap.comp «D».ofNativeSlots
    let H := gaussianTensorRead T (angularMenu G m sm density sd body compact c hc floor)
    ∀ᵐ θ ∂μ,∀ j y,materialWidthCoefficient j H ((key θ,z),y)=
      ((L.siteIntensity t z*data.jacobian z)*(U.weight z θ:ℝ)) • L.kernelCoefficient j z y (U.angle z θ) := by
  intro L T H
  filter_upwards [U.mark z,U.factor z] with θ mark weight
  intro j y
  let aθ := U.angle z θ
  let α := (L.siteIntensity t z*data.jacobian z)*(U.weight z θ:ℝ)
  let h := L.resolved z y aθ
  have placed := U.center (0,z) hz
  have original : h=fun d : ℝ => data.transport.symm (extended («D»:=«D») (G:=G) y aθ (d,z)) := by
    funext d
    exact if_pos placed
  have sh : ContDiff ℝ ∞ h := by
    rw [original]
    exact data.transport.symm.toContinuousLinearMap.contDiff.comp
      ((extended_smooth («D»:=«D») (G:=G) y aθ).comp (contDiff_id.prodMk contDiff_const))
  have tube : ∀ᶠ d in 𝓝 (0:ℝ),(d,z)∈O := (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (op.mem_nhds hz)
  have germs : (fun d : ℝ => H ((key θ,(d,z)),y))=ᶠ[𝓝 (0:ℝ)] fun d => α • h d := by
    filter_upwards [tube] with d hd
    let slots := fun a : Fin n × Fin n => (G.mark aθ (d,z)).cutSlot G.cutoff G.coordinate G.grade G.multi 0 y
      (nativeSlotBasis n a.1) (nativeSlotBasis n a.2)
    change T (fun a => (weightedGaussianMark (density (key θ,(d,z))) (m (key θ,(d,z)))).cutSlot
      G.cutoff G.coordinate G.grade G.multi 0 y (nativeSlotBasis n a.1) (nativeSlotBasis n a.2))=α • h d
    rw [mark d hd,weight d hd,original]
    simp only [weightedGaussianMark_slot]
    exact T.map_smul α slots
  have jets := (germs.iteratedFDeriv ℝ j).eq_of_nhds
  rw [iteratedFDeriv_const_smul_apply' (sh.contDiffAt.of_le (by simp))] at jets
  change materialWidthCoefficient j H ((key θ,z),y)=α • (((j.factorial:ℝ)⁻¹) • iteratedDeriv j h 0)
  rw [materialWidthCoefficient_apply j H (gaussianTensorRead_smooth ..),iteratedDeriv_eq_iteratedFDeriv,
    iteratedDeriv_eq_iteratedFDeriv,jets]
  simp only [ContinuousMultilinearMap.smul_apply,smul_comm α ((j.factorial:ℝ)⁻¹)]

/-- Test the genuine center amplitude on the physical measure used
before drawing. The domain guard is needed only where χ can contribute. -/
theorem native_center_continuum (sm : PolynomialMarkSmooth m) (sd : ContDiff ℝ ∞ density)
    (body : Set Par) (compact : IsCompact body) (c : ℝ) (hc : 0<c)
    (floor : ∀ p∈body,∀ y : X,c*‖y‖^2≤(m p).damping y y)
    (op : IsOpen O) (U : AngularMaterialRealization plan data polar order vanish t μ key m density O)
    (χ : X → ℝ) (guard : ∀ z∈tsupport χ,((0:ℝ),z)∈O)
    (j : ℕ) (read : ∀ z∈tsupport χ,∀ y,MeasurableEmbedding (U.angle z) ∨ AEStronglyMeasurable
      ((plan.materialFromEnergy data polar order vanish).kernelCoefficient j z y)
      ((plan.materialFromEnergy data polar order vanish).siteLaw z)) (d : ℝ) :
    let L := plan.materialFromEnergy data polar order vanish
    let T := data.transport.symm.toContinuousLinearMap.comp «D».ofNativeSlots
    let H := materialWidthCoefficient j (gaussianTensorRead T (angularMenu G m sm density sd body compact c hc floor))
    angularSiteContinuum μ key χ H d=fun x => (d^n)⁻¹ •
      ∫ z : X,χ z • L.toTaylor.centerAmplitude t j (siteOffset d x z) z := by
  intro L T H
  funext x
  apply congrArg ((d^n)⁻¹ • ·)
  apply integral_congr_ae
  apply ae_of_all
  intro z
  by_cases hz : z∈tsupport χ
  · exact congrArg (χ z • ·) (material_centerAmplitude_eq sm sd body compact c hc floor op U j z
      (siteOffset d x z) (guard z hz) (read z hz _)).symm
  · simp only [image_eq_zero_of_notMem_tsupport hz,zero_smul]

end GaussianSourcePlan

private theorem choose_conull_in_stratum {α : Type*} [MeasurableSpace α] (μ : Measure α) (U : Set α)
    (nonzero : μ U≠0) {p : α → Prop} (good : ∀ᵐ θ ∂μ,p θ) :
    ∃ θ∈U,p θ := by
  by_contra! none
  have avoid : ∀ᵐ θ ∂μ,θ∉U := good.mono fun θ hθ hin => none θ hin hθ
  apply nonzero
  simpa [ae_iff] using avoid

/-- Actual finite positive rules at reached sites. Good events may be
proper subsets of their assigned strata; only their original positive
mass is used. All kernel orders at the elected node then have their
physical values, with the original site intensity, Jacobian and weight. -/
theorem exists_native_kernel_nodes {ι₀ : Type*} (sites : Finset ι₀) (center : ι₀ → X)
    (sm : PolynomialMarkSmooth m) (sd : ContDiff ℝ ∞ density)
    (body : Set Par) (compact : IsCompact body) (c : ℝ) (hc : 0<c)
    (floor : ∀ p∈body,∀ y : X,c*‖y‖^2≤(m p).damping y y)
    (op : IsOpen O) (U : GaussianSourcePlan.AngularMaterialRealization plan data polar order vanish t μ key m density O)
    (reached : ∀ i∈sites,((0:ℝ),center i)∈O) (L : ℕ) (good : ↥sites → Fin L → Set Θ)
    (mass : ∀ i l,μ (good i l)≠0) :
    let material := plan.materialFromEnergy data polar order vanish
    let T := data.transport.symm.toContinuousLinearMap.comp «D».ofNativeSlots
    let H := gaussianTensorRead T (GaussianSourcePlan.angularMenu G m sm density sd body compact c hc floor)
    ∃ node : ↥sites → Fin L → Θ,(∀ i l,node i l∈good i l) ∧ ∀ i l,
      let z := center i.val
      let θ := node i l
      ∀ j y,materialWidthCoefficient j H ((key θ,z),y)=
        ((material.siteIntensity t z*data.jacobian z)*(U.weight z θ:ℝ)) • material.kernelCoefficient j z y (U.angle z θ) := by
  intro material T H
  have actual (i : ↥sites) := GaussianSourcePlan.native_mark_coefficients_ae sm sd body compact c hc floor op U
    (center i.val) (reached _ i.property)
  choose node hit jet using fun (i : ↥sites) (l : Fin L) => choose_conull_in_stratum μ (good i l) (mass i l) (actual i)
  exact ⟨node,hit,jet⟩

/-- End-to-end comparison on the physical kernel. The raw plan and
mark extension are fixed before mesh, nodes, corrected weights and
observer. For each attained angular realization, a positive allowed
subset of each stratum suffices. The sum uses the corresponding actual
angle in the original global position pair. -/
theorem exists_original_hermitian_sampling [Nonempty Θ] [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (sm : PolynomialMarkSmooth m) (sd : ContDiff ℝ ∞ density)
    (body : Set Par) (compactBody : IsCompact body) (c : ℝ) (hc : 0<c)
    (floor : ∀ p∈body,∀ y : X,c*‖y‖^2≤(m p).damping y y)
    (coords : Θ → σ → ℝ) (cc : Continuous coords) (lo hi : σ → ℝ) (ordered : ∀ j,lo j<hi j)
    (box : Set.pi univ (fun j => Ioo (lo j) (hi j))⊆Set.range coords)
    (a : Ang) (cap : ℝ) (χ : X → ℝ) (sc : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (covered : ∀ p∈contractedAngularBody coords a cap,∀ z∈tsupport χ,(p,((0:ℝ),z))∈body)
    (j P N J : ℕ) :
    let material := plan.materialFromEnergy data polar order vanish
    ∃ Cθ ≥ (0:ℝ),∃ Cz ≥ (0:ℝ),∃ (L : ℕ) (_ : 0<L) (stratum : Fin L → Set Θ),
    (∀ l,IsOpen (stratum l) ∧ (stratum l).Nonempty) ∧
    ∀ r : Pos,let sites := physicalLatticeSites (tsupport χ) compact r
    let z := fun i : ↥sites => physicalLatticeSite (r:ℝ) i.val
    ∀ ρ ∈ Icc (0:ℝ) cap,let key := fun θ => a+ρ • angularVector coords θ
    ∀ (O : Set Phase),IsOpen O → (∀ x∈tsupport χ,((0:ℝ),x)∈O) →
    ∀ U : GaussianSourcePlan.AngularMaterialRealization plan data polar order vanish t μ key m density O,
    (∀ x∈tsupport χ,∀ y,MeasurableEmbedding (U.angle x) ∨ AEStronglyMeasurable
      (material.kernelCoefficient j x y) (material.siteLaw x)) →
    ∀ good : ↥sites → Fin L → Set Θ,(∀ i l,μ (good i l)≠0) → (∀ i l,good i l⊆stratum l) →
    ∃ R : ∀ i : ↥sites,PositiveMomentRule (samplingProbability μ)
      (polynomialMoments (polynomialMomentExponent (σ:=σ) P) coords) L,
    (∀ i l,(R i).node l∈good i l) ∧ (∀ i,∑ l,μ.real univ*(R i).weight l=μ.real univ) ∧
    ∀ d : Pos,(r:ℝ)≤d → (d:ℝ)≤1 → 
    let sampled := fun x => μ.real univ • (((r:ℝ)/(d:ℝ))^n • (∑ i : ↥sites,χ (z i) •
      ∑ l,let θ := (R i).node l
        (R i).weight l • (((material.siteIntensity t (z i)*data.jacobian (z i))*(U.weight (z i) θ:ℝ)) •
          material.kernelCoefficient j (z i) (siteOffset d x (z i)) (U.angle (z i) θ))))
    let smoothMean := fun x => ((d:ℝ)^n)⁻¹ • ∫ q : X,χ q • material.toTaylor.centerAmplitude t j (siteOffset d x q) q
    ∀ x : X,∀ k≤J,(d:ℝ)^k*‖iteratedFDeriv ℝ k (fun q => sampled q-smoothMean q) x‖≤
      Cθ*ρ^(P+1)+Cz*((r:ℝ)/(d:ℝ))^N := by
  intro material
  let menu := GaussianSourcePlan.angularMenu G m sm density sd body compactBody c hc floor
  let T := data.transport.symm.toContinuousLinearMap.comp «D».ofNativeSlots
  let F := materialWidthCoefficient j (gaussianTensorRead T menu)
  obtain ⟨Cθ,hθ,Cz,hz,L,hL,stratum,openSet,source⟩ := exists_material_angular_spatial_strata μ coords cc lo hi ordered box
    a cap χ sc compact menu G.plateau covered T j P N J
  refine ⟨Cθ,hθ,Cz,hz,L,hL,stratum,openSet,?_⟩
  intro r sites z ρ hr key O op guard U read good mass inside
  have achieved (i : Ix) (hi : i∈sites) : ((0:ℝ),physicalLatticeSite (r:ℝ) i)∈O :=
    guard _ ((mem_physicalLatticeSites (tsupport χ) compact r i).mp hi)
  obtain ⟨node,hit,same⟩ := exists_native_kernel_nodes sites (physicalLatticeSite (r:ℝ)) sm sd body compactBody c hc floor
    op U achieved L good mass
  obtain ⟨R,names,distributed,estimate⟩ := source r node (fun i l => inside i l (hit i l))
  refine ⟨R,fun i l => by rw [names i]; exact hit i l,distributed,?_⟩
  intro d rd d1 sampled smoothMean x k hk
  have selected : (fun q => μ.real univ • angularSiteSample sites r d R key χ F q)=sampled := by
    funext q
    apply congrArg (μ.real univ • ·)
    apply congrArg ((((r:ℝ)/(d:ℝ))^n) • ·)
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg (χ (z i) • ·)
    apply Finset.sum_congr rfl
    intro l _
    apply congrArg ((R i).weight l • ·)
    rw [names i]
    exact same i l j (siteOffset d q (z i))
  have exactCenter : angularSiteContinuum μ key χ F d=smoothMean :=
    GaussianSourcePlan.native_center_continuum sm sd body compactBody c hc floor op U χ guard j read d
  have equal : (fun q => sampled q-smoothMean q)=
      (fun q => μ.real univ • angularSiteSample sites r d R key χ F q-angularSiteContinuum μ key χ F d q) := by
    rw [← selected,← exactCenter]
  rw [equal]
  exact estimate ρ hr d rd d1 x k hk

end NativeSource

section CenterHistory

open CriticalEmbedding.Phase1 Correction.Phase1 Installation
open scoped ENNReal
variable {k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
variable {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}

namespace SpatialGaussianFamily
variable (G : SpatialGaussianFamily A I) (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))

/-- Restrict the smooth representative supplied by the buffered moment
construction to the active chart. Every center derivative vanishes
off the closed window support, so zero extension across the chart
boundary preserves smoothness in every grade. -/
theorem centerWindow_supported_operator (t : MeanIntensityField A) (χ : X → ℝ)
    (sc : ContDiff ℝ ∞ χ) (inside : tsupport χ ⊆ «D».domain) (grade : ℕ)
    (extension : ∃ f : X → StrongDual ℝ S, ContDiff ℝ ∞ f ∧
      ∀ z : «D».domain, f z.val = (G.table pol).operator grade (centerWindowIntensity χ t) z) :
    ∃ f : X → StrongDual ℝ S, ContDiff ℝ ∞ f ∧ tsupport f ⊆ tsupport χ ∧
      ∀ z : «D».domain, f z.val = (G.table pol).operator grade (centerWindowIntensity χ t) z := by
  obtain ⟨f,smooth,read⟩ := extension
  let g := «D».domain.indicator f
  have onDomain (x : X) (hx : x ∈ «D».domain) : g x = f x := indicator_of_mem hx f
  have onChart (z : «D».domain) : g z.val =
      (G.table pol).operator grade (centerWindowIntensity χ t) z :=
    (onDomain z.val z.property).trans (read z)
  have support : tsupport g ⊆ tsupport χ := by
    change closure (Function.support g) ⊆ tsupport χ
    apply closure_minimal _ (isClosed_tsupport χ)
    intro x hx
    change g x ≠ 0 at hx
    by_contra ho
    apply hx
    by_cases hd : x ∈ «D».domain
    · exact (onChart ⟨x,hd⟩).trans (G.centerWindow_operator_off pol t χ sc grade ⟨x,hd⟩ ho)
    · exact indicator_of_notMem hd f
  refine ⟨g,contDiff_iff_contDiffAt.mpr ?_,support,onChart⟩
  intro x
  by_cases hx : x ∈ «D».domain
  · apply smooth.contDiffAt.congr_of_eventuallyEq
    filter_upwards [«D».openDomain.mem_nhds hx] with y hy
    exact onDomain y hy
  · have off : x ∉ tsupport g := fun h ↦ hx (inside (support h))
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp off)

/-- The zero grade recovers the old partition-weighted leading term
globally, regardless of the representative chosen outside the chart. -/
theorem centerWindow_supported_operator_zero (t : MeanIntensityField A) (χ : X → ℝ)
    (inside : tsupport χ ⊆ «D».domain) (g f : X → StrongDual ℝ S)
    (support : tsupport g ⊆ tsupport χ)
    (weighted : ∀ z : «D».domain, g z.val = (G.table pol).operator 0 (centerWindowIntensity χ t) z)
    (old : ∀ z : «D».domain, f z.val = (G.table pol).operator 0 t z) :
    g = fun x ↦ χ x • f x := by
  funext x
  by_cases hx : x ∈ «D».domain
  · exact (weighted ⟨x,hx⟩).trans ((G.centerWindow_operator_zero pol t χ ⟨x,hx⟩).trans
      (congrArg (χ x • ·) (old ⟨x,hx⟩).symm))
  · have hχ : x ∉ tsupport χ := fun h ↦ hx (inside h)
    have hg : x ∉ tsupport g := fun h ↦ hχ (support h)
    have a : g x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hg).eq_of_nhds
    have b : χ x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hχ).eq_of_nhds
    rw [a,b,zero_smul]

#print axioms centerWindow_supported_operator
#print axioms centerWindow_supported_operator_zero

/-- At positive width the multiplier is read at the true sampling
center. This identity also holds for a center outside the active menu. -/
theorem centerWindow_physicalAmplitude (a : I) (t : MeanIntensityField A) (χ : X → ℝ)
    (x y : X) (d : ℝ) :
    let L := (G.mother pol a).atNativeCenter x
    L.physicalAmplitude (centerWindowIntensity χ t) y d =
      χ (x - d • y) • L.physicalAmplitude t y d := by
  intro L
  let z := x - d • y
  have shift : L.shiftedCenter y d = z := by
    change x + d • (-y) = x - d • y
    rw [smul_neg, sub_eq_add_neg]
  have factor : L.siteIntensity (centerWindowIntensity χ t) z = χ z * L.siteIntensity t z := by
    by_cases hz : z ∈ «D».domain
    · exact (G.mother_intensity pol a ⟨z,hz⟩ (centerWindowIntensity χ t)).trans
        (congrArg (fun b ↦ χ z * b) (G.mother_intensity pol a ⟨z,hz⟩ t).symm)
    · have inactive : L.site z = none := by
        change spatialMaterialName G.labels a z = none
        rw [spatialMaterialName, dif_neg hz]
      simp only [MaterialPrimarySource.siteIntensity, inactive, mul_zero]
  change L.physicalAmplitude (centerWindowIntensity χ t) y d = χ z • L.physicalAmplitude t y d
  simp only [MaterialPrimarySource.physicalAmplitude, shift, factor, smul_smul, mul_assoc]

/-- Collect the translated center coefficients for an arbitrary signed
history. The chart partition is already in the intensity, so the
inhomogeneous targets may come from the shared global recurrence. -/
def centerHistoryPolynomial (degree : ℕ) (hist : Fin (degree+1) → MeanIntensityField A)
    (d : ℝ) (x : X) : StrongDual ℝ S :=
  if hx : x ∈ «D».domain then
    ∑ j : Fin (degree+1), d^j.val • ∑ l ∈ Finset.range (degree-j.val+1),
      d^l • (G.table pol).operator l (hist j) ⟨x,hx⟩
  else 0

/-- Read the same finite polynomial by total degree. At each grade the
term with l = 0 is the only one using the current density. -/
theorem centerHistoryPolynomial_at (degree : ℕ) (hist : ℕ → MeanIntensityField A)
    (d : ℝ) (z : «D».domain) :
    G.centerHistoryPolynomial pol degree (fun j ↦ hist j.val) d z.val =
      ∑ q ∈ Finset.range (degree+1), d^q • ∑ l : Fin (q+1),
        (G.table pol).operator l.val (hist (q-l.val)) z := by
  classical
  let f := fun h l : ℕ ↦ d^(h+l) • (G.table pol).operator l (hist h) z
  let coeff := fun k ↦ ∑ l : Fin (k+1), (G.table pol).operator l.val (hist (k-l.val)) z
  have group : (∑ h ∈ Finset.range (degree+1), d^h • ∑ l ∈ Finset.range (degree-h+1),
      d^l • (G.table pol).operator l (hist h) z) = ∑ k ∈ Finset.range (degree+1), d^k • coeff k := by
    calc
      _ = ∑ h ∈ Finset.range (degree+1), ∑ l ∈ Finset.range (degree+1-h), f h l := by
        apply Finset.sum_congr rfl
        intro h hh
        have eq : degree+1-h = degree-h+1 := by have := Finset.mem_range.mp hh; omega
        simp only [eq,f,Finset.smul_sum,smul_smul,pow_add]
      _ = ∑ k ∈ Finset.range (degree+1), ∑ h ∈ Finset.range (k+1), f h (k-h) :=
        (Finset.sum_range_diag_flip (degree+1) f).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        let g := fun l : ℕ ↦ d^k • (G.table pol).operator l (hist (k-l)) z
        have refl : (∑ h ∈ Finset.range (k+1), f h (k-h)) =
            ∑ h ∈ Finset.range (k+1), g (k+1-1-h) := by
          apply Finset.sum_congr rfl
          intro h hh
          have le : h ≤ k := by have := Finset.mem_range.mp hh; omega
          simp only [f,g,Nat.add_sub_cancel,Nat.sub_sub_self le,Nat.add_sub_of_le le]
        rw [refl,Finset.sum_range_reflect]
        simp only [coeff,Finset.smul_sum]
        exact Finset.sum_range g
  rw [centerHistoryPolynomial, dif_pos z.property]
  rw [Finset.sum_range (fun h ↦ d^h • ∑ l ∈ Finset.range (degree-h+1),
    d^l • (G.table pol).operator l (hist h) z)] at group
  exact group

/-- Total-degree diagonal in the same order as the tensor placement
identity, now on the entire chart model. -/
theorem centerWindow_history_diagonal (degree : ℕ) (hist : ℕ → MeanIntensityField A)
    (χ : X → ℝ) (inside : tsupport χ ⊆ «D».domain)
    (rows : ℕ → ℕ → X → StrongDual ℝ S)
    (support : ∀ j l, tsupport (rows j l) ⊆ tsupport χ)
    (read : ∀ j l, ∀ z : «D».domain,
      rows j l z.val = (G.table pol).operator l (centerWindowIntensity χ (hist j)) z)
    (d : ℝ) :
    G.centerHistoryPolynomial pol degree (fun j ↦ centerWindowIntensity χ (hist j.val)) d =
      fun x ↦ ∑ q ∈ Finset.range (degree+1), d^q •
        ∑ l : Fin (q+1), rows (q-l.val) l.val x := by
  funext x
  by_cases hx : x ∈ «D».domain
  · let z : «D».domain := ⟨x,hx⟩
    refine (G.centerHistoryPolynomial_at pol degree
      (fun j ↦ centerWindowIntensity χ (hist j)) d z).trans ?_
    apply Finset.sum_congr rfl
    intro q _
    apply congrArg (d^q • ·)
    apply Finset.sum_congr rfl
    intro l _
    exact (read (q-l.val) l.val z).symm
  · have dead (j l : ℕ) : rows j l x = 0 := by
      have off : x ∉ tsupport (rows j l) := fun h ↦ hx (inside (support j l h))
      exact (notMem_tsupport_iff_eventuallyEq.mp off).eq_of_nhds
    simp [centerHistoryPolynomial,hx,dead]

#print axioms centerWindow_history_diagonal

/-- The global center polynomial splits into the current leading row
and the lower stages in exactly the order of the triangular recursion.
The identity also holds outside the chart, so it can be differentiated
without making a choice of continuation near the boundary. -/
theorem centerWindow_history_split (degree : ℕ) (hist : ℕ → MeanIntensityField A)
    (χ : X → ℝ) (inside : tsupport χ ⊆ «D».domain)
    (rows : ℕ → ℕ → X → StrongDual ℝ S)
    (support : ∀ j l, tsupport (rows j l) ⊆ tsupport χ)
    (read : ∀ j l, ∀ z : «D».domain,
      rows j l z.val = (G.table pol).operator l (centerWindowIntensity χ (hist j)) z)
    (d : ℝ) :
    G.centerHistoryPolynomial pol degree (fun j ↦ centerWindowIntensity χ (hist j.val)) d =
      fun x ↦ ∑ q ∈ Finset.range (degree+1), d^q •
        (rows q 0 x + ∑ l : Fin q, rows (q-(l.val+1)) (l.val+1) x) := by
  rw [G.centerWindow_history_diagonal pol degree hist χ inside rows support read d]
  funext x
  apply Finset.sum_congr rfl
  intro q _
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ]

#print axioms centerWindow_history_split

/-- One cutoff scale and one compact center neighborhood work for every
derivative order of the sum. Neither the signed inputs nor their products
with the center window have to be divided by the window. -/
theorem exists_center_history_jet_remainder (degree : ℕ) (hist : Fin (degree+1) → MeanIntensityField A)
    (data : ∀ (j : Fin (degree+1)) (a : I), G.Coefficients a (hist j))
    (centers : Set X) (compact : IsCompact centers) (inside : centers ⊆ «D».domain) :
    let packet := fun (d : ℝ) ↦ fun (z : «D».domain) b l ↦ ∑ j : Fin (degree+1), d^j.val * hist j z b l
    ∃ r > 0, (∀ a, r ≤ (G.plan a).cap) ∧ ∃ flight > 0,
      ∀ m N : ℕ, ∃ fee ≥ 0, ∀ d ∈ Ioc (0:ℝ) r,
        (∀ a, G.radius a d ∈ Ioc (0:ℝ) 1 ∧ |d/G.radius a d| ≤ flight) →
        let err := fun x : X ↦
          let source := fun a ↦ (G.mother pol a).atNativeCenter x
          (∑ a, (source a).transport (∫ y, (source a).physicalAmplitude (packet d) y d ∂(source a).nativeMeasure)) -
            (G.centerHistoryPolynomial pol degree hist d x)
        ∀ z : «D».domain, z.1 ∈ centers →
        let src := fun a ↦ (G.mother pol a).atNativeCenter z.1
        (∀ a, Integrable (fun y ↦ (src a).physicalAmplitude (packet d) y d) (src a).nativeMeasure) ∧
        ContDiffAt ℝ ∞ err z.1 ∧ ∀ k ≤ m, ‖iteratedFDeriv ℝ k err z.1‖ ≤ fee*(d^(degree+1)+∑ a, (G.radius a d)^N) := by
  classical
  intro packet
  let J := Fin (degree+1)
  obtain ⟨K,hK,covered,domain⟩ := exists_compact_between compact «D».openDomain inside
  choose rad hr cap trav ht buy using fun p : J × I ↦
    G.exists_mother_continuum_taylor_jet_remainder pol p.2 (hist p.1) (data p.1 p.2) K hK domain
  have small : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ p : J × I, s < min (rad p) (trav p) :=
    eventually_all.2 (fun p ↦ (eventually_lt_nhds (lt_min (hr p) (ht p))).filter_mono nhdsWithin_le_nhds)
  obtain ⟨s,hs,h⟩ := ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).and small).exists
  have fit (p : J × I) := (h p).le.trans (min_le_left ..)
  have go (p : J × I) := (h p).le.trans (min_le_right ..)
  refine ⟨min s 1,lt_min hs one_pos,fun a ↦ (min_le_left ..).trans ((fit ((0:J),a)).trans (cap _)),s,hs,?_⟩
  intro m N
  choose cost pos price using fun p : J × I ↦ buy p m (degree-p.1.val) N
  refine ⟨∑ a : I, ∑ j : J, cost (j,a),Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ pos _)),?_⟩
  intro d hd bounds err
  let src := fun (a : I) (x : X) ↦ (G.mother pol a).atNativeCenter x
  let f := fun (j : J) (a : I) (x y : X) ↦ (src a x).physicalAmplitude (hist j) y d
  let P := fun (j : J) (a : I) (x : X) ↦ ∑ l ∈ Finset.range (degree-j.val+1),
    d^l • (src a x).toTaylor.coefficient (hist j) l
  let totalValue := fun (j : J) (a : I) (x : X) ↦ (src a x).transport (∫ y, f j a x y ∂(src a x).nativeMeasure)
  let diff := fun (j : J) (a : I) x ↦ totalValue j a x - P j a x
  have paid (x : X) (hx : x ∈ K) (j : J) (a : I) :
      Integrable (f j a x) (src a x).nativeMeasure ∧ ContDiffAt ℝ ∞ (diff j a) x ∧ ∀ k ≤ m,
        ‖iteratedFDeriv ℝ k (diff j a) x‖ ≤ cost (j,a)*(d^(degree-j.val+1)+(G.radius a d)^N) :=
    price (j,a) x hx d ⟨hd.1,hd.2.trans ((min_le_left ..).trans (fit _))⟩
      (bounds a).1 ((bounds a).2.trans (go _))
  have intensity (L : MaterialPrimarySource A) (x : X) :
      L.siteIntensity (packet d) x = ∑ j : J, d^j.val * L.siteIntensity (hist j) x := by
    cases hsite : L.site x with
    | none => simp [MaterialPrimarySource.siteIntensity,hsite]
    | some label =>
      rcases label with ⟨w,b,l⟩
      simp [MaterialPrimarySource.siteIntensity,hsite,packet,J]
  have amplitude (a : I) (x y : X) :
      (src a x).physicalAmplitude (packet d) y d = ∑ j : J, d^j.val • f j a x y := by
    simp only [f,MaterialPrimarySource.physicalAmplitude,intensity,Finset.sum_mul,Finset.sum_smul,smul_smul,mul_assoc]
  have int (a : I) (x : X) (hx : x ∈ K) : Integrable (fun y ↦ (src a x).physicalAmplitude (packet d) y d)
      (src a x).nativeMeasure := by
    rw [funext (amplitude a x)]
    exact integrable_finsetSum _ (fun j _ ↦ (paid x hx j a).1.smul (d^j.val))
  have continuum (a : I) (x : X) (hx : x ∈ K) : (src a x).transport
      (∫ y, (src a x).physicalAmplitude (packet d) y d ∂(src a x).nativeMeasure) =
      ∑ j : J, d^j.val • totalValue j a x := by
    have intJ (j : J) : Integrable (fun y ↦ d^j.val • f j a x y) (src a x).nativeMeasure :=
      (paid x hx j a).1.smul (d^j.val)
    rw [funext (amplitude a x),integral_finsetSum _ (fun j _ ↦ intJ j)]
    simp only [integral_smul,map_sum,map_smul,totalValue]
  have tableSum (z : «D».domain) (t : MeanIntensityField A) (l : ℕ) :
      (G.table pol).operator l t z = ∑ a, (src a z.1).toTaylor.coefficient t l := by
    let term := fun u : (b : Fin (A z).count) × Fin ((A z).menu b).count ↦ ((G.table pol).source z u.1 u.2).toTaylor.coefficient t l
    calc
      _ = ∑ u, term u := (Fintype.sum_sigma term).symm
      _ = ∑ a, term (G.labels z a) := ((G.labels z).sum_comp term).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        change ((G.mother pol ((G.labels z).symm (G.labels z a))).atNativeCenter z.1).toTaylor.coefficient t l = _
        rw [Equiv.symm_apply_apply]
  have regroup (z : «D».domain) : (∑ a : I, ∑ j : J, d^j.val • P j a z.1) =
      G.centerHistoryPolynomial pol degree hist d z.1 := by
    rw [centerHistoryPolynomial,dif_pos z.property,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp only [P,tableSum,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
  intro z hz source
  have hzK := interior_subset (covered hz)
  have germ : err =ᶠ[𝓝 z.1] fun x ↦ ∑ a, ∑ j : J, d^j.val • diff j a x := by
    filter_upwards [isOpen_interior.mem_nhds (covered hz)] with x hx
    have hKx := interior_subset hx
    change (∑ a : I, (src a x).transport (∫ y, (src a x).physicalAmplitude (packet d) y d ∂(src a x).nativeMeasure)) -
      _ = ∑ a : I, ∑ j : J, d^j.val • diff j a x
    rw [←regroup ⟨x,domain hKx⟩]
    simp only [fun a ↦ continuum a x hKx,diff,smul_sub,Finset.sum_sub_distrib]
  have stage (a : I) : ContDiffAt ℝ ∞ (fun x ↦ ∑ j : J, d^j.val • diff j a x) z.1 :=
    ContDiffAt.sum (fun j _ ↦ (paid z.1 hzK j a).2.1.const_smul _)
  refine ⟨fun a ↦ int a z.1 hzK,(ContDiffAt.sum (fun a _ ↦ stage a)).congr_of_eventuallyEq germ,?_⟩
  intro k hk
  rw [((germ.iteratedFDeriv ℝ k).eq_of_nhds),iteratedFDeriv_fun_sum_apply (fun a _ ↦ (stage a).of_le (by simp))]
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  rw [iteratedFDeriv_fun_sum_apply (fun j _ ↦ ((paid z.1 hzK j a).2.1.const_smul _).of_le (by simp))]
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [iteratedFDeriv_const_smul_apply' ((paid z.1 hzK j a).2.1.of_le (by simp)),
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hd.1.le _)]
  have power : d^j.val*d^(degree-j.val+1) = d^(degree+1) := by rw [←pow_add]; congr 1; omega
  have unit : d^j.val ≤ 1 := pow_le_one₀ hd.1.le (hd.2.trans (min_le_right ..))
  have tail : d^j.val*(G.radius a d)^N ≤ ∑ b, (G.radius b d)^N :=
    (mul_le_of_le_one_left (pow_nonneg (bounds a).1.1.le _) unit).trans
      (Finset.single_le_sum (fun b _ ↦ pow_nonneg (bounds b).1.1.le _) (Finset.mem_univ a))
  calc
    _ ≤ d^j.val*(cost (j,a)*(d^(degree-j.val+1)+(G.radius a d)^N)) :=
      mul_le_mul_of_nonneg_left ((paid z.1 hzK j a).2.2 k hk) (pow_nonneg hd.1.le _)
    _ = cost (j,a)*(d^(degree+1)+d^j.val*(G.radius a d)^N) := by rw [←power]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl tail) (pos _)

/-- The order of the cutoff tail can be chosen uniformly in the
observation derivatives once the power of the cutoff has been fixed. -/
theorem exists_power_center_history_jet_remainder (degree : ℕ)
    (hist : Fin (degree+1) → MeanIntensityField A) {ν : ℝ} (positive : 0 < ν) (small : ν < 1)
    (radius : ∀ a (d : ℝ), 0 < d → G.radius a d = d^ν)
    (data : ∀ (j : Fin (degree+1)) (a : I), G.Coefficients a (hist j))
    (centers : Set X) (compact : IsCompact centers) (inside : centers ⊆ «D».domain) :
    let packet := fun (d : ℝ) ↦ fun (z : «D».domain) b l ↦ ∑ j : Fin (degree+1), d^j.val * hist j z b l
    ∃ r > 0, (∀ a, r ≤ (G.plan a).cap) ∧ ∀ m : ℕ, ∃ fee ≥ 0, ∀ d ∈ Ioc (0:ℝ) r,
      let err := fun x : X ↦
        let source := fun a ↦ (G.mother pol a).atNativeCenter x
        (∑ a, (source a).transport (∫ y, (source a).physicalAmplitude (packet d) y d ∂(source a).nativeMeasure)) -
          (G.centerHistoryPolynomial pol degree hist d x)
      ∀ z : «D».domain, z.1 ∈ centers →
      let src := fun a ↦ (G.mother pol a).atNativeCenter z.1
      (∀ a, Integrable (fun y ↦ (src a).physicalAmplitude (packet d) y d) (src a).nativeMeasure) ∧
      ContDiffAt ℝ ∞ err z.1 ∧ ∀ k ≤ m, ‖iteratedFDeriv ℝ k err z.1‖ ≤ fee*d^(degree+1) := by
  classical
  intro packet
  obtain ⟨r,hr,cap,s,hs,buy⟩ := G.exists_center_history_jet_remainder pol degree hist data centers compact inside
  have nonzero : ∀ᶠ d in 𝓝[>] (0:ℝ), d^ν ≠ 0 := by
    filter_upwards [(self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ))] with d hd
    exact (Real.rpow_pos_of_pos hd ν).ne'
  obtain ⟨η,hη,flight⟩ := exists_gaussian_radius_width (ρ := fun d : ℝ ↦ d^ν) s hs
    (gaussian_power_effective_radius small) nonzero
  obtain ⟨N,hN⟩ := exists_nat_gt (((degree+1:ℕ):ℝ)/ν)
  have order : ((degree+1:ℕ):ℝ) ≤ ν*(N:ℝ) := by
    simpa only [mul_comm ν] using ((div_lt_iff₀ positive).mp hN).le
  refine ⟨min r (min η 1),lt_min hr (lt_min hη one_pos),fun a ↦ (min_le_left ..).trans (cap a),?_⟩
  intro m
  obtain ⟨fee,hfee,paid⟩ := buy m N
  refine ⟨fee*(1+(Fintype.card I : ℝ)),by positivity,?_⟩
  intro d hd err z hz src
  have limit := hd.2.trans (min_le_right ..)
  have unit : d ≤ 1 := limit.trans (min_le_right ..)
  have reach (a : I) : G.radius a d ∈ Ioc (0:ℝ) 1 ∧ |d/G.radius a d| ≤ s := by
    rw [radius a d hd.1]
    exact ⟨⟨Real.rpow_pos_of_pos hd.1 ν,Real.rpow_le_one hd.1.le unit positive.le⟩,
      (flight d ⟨hd.1,limit.trans (min_le_left ..)⟩).2⟩
  have term (a : I) : (G.radius a d)^N ≤ d^(degree+1) := by
    rw [radius a d hd.1]
    simpa only [Real.rpow_mul hd.1.le,Real.rpow_natCast] using
      (Real.rpow_le_rpow_of_exponent_ge hd.1 unit order)
  have tail : (∑ a, (G.radius a d)^N) ≤ (Fintype.card I : ℝ)*d^(degree+1) := calc
    _ ≤ ∑ _a : I, d^(degree+1) := Finset.sum_le_sum (fun a _ ↦ term a)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  obtain ⟨integrable,smooth,estimate⟩ := paid d ⟨hd.1,hd.2.trans (min_le_left ..)⟩ reach z hz
  refine ⟨integrable,smooth,fun k hk ↦ (estimate k hk).trans ?_⟩
  calc
    _ ≤ fee*(d^(degree+1)+(Fintype.card I : ℝ)*d^(degree+1)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl tail) hfee
    _ = _ := by ring

end SpatialGaussianFamily
end CenterHistory

end CriticalEmbedding.Endpoint
end
