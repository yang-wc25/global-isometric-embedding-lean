import CriticalEmbedding.Endpoint.PhysicalPrimaryCovector
import CriticalEmbedding.Endpoint.PrimaryCovectorCutoff
import CriticalEmbedding.Endpoint.SpatialPrimaryPolarization

/-!
# Native spatial derivatives of the original complex carrier

At a physical observation x, translation by v*u gives the original
carrier value times an exponential with zero constant term. Its linear
coefficient contains the two distinct ratios v/d² and v/d. Its Hessian
contains (v/d)². The unit ball of these finite-dimensional coefficients
pays all derivatives of the second exponential at zero. Thus the modulus
of the first factor, including its full anisotropic Gaussian decay, is
available in every derivative estimate.
-/
noncomputable section
open Set Filter Metric GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Continuation
open scoped BigOperators Matrix ComplexOrder ContDiff Topology
namespace CriticalEmbedding.Endpoint.PrimaryGaussianTransport

open CriticalEmbedding.Endpoint CriticalEmbedding.Phase1 CriticalEmbedding.Convergence CriticalEmbedding.Installation
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Convergence.Smoothing
open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance jetChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance jetChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))

variable {n : ℕ}
private abbrev Xn (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Row (n : ℕ) := Xn n →L[ℝ] ℂ
private abbrev Hess (n : ℕ) := Xn n →L[ℝ] Row n

private theorem carrier_linear_continuous (U V : Type*)
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (T : U →ₗ[ℝ] V) :
    Continuous T := T.continuous_of_finiteDimensional

private theorem carrier_unit_compact (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    IsCompact {u : V | ‖u‖ ≤ (1 : ℝ)} := by
  letI : ProperSpace V := FiniteDimensional.proper ℝ V
  simpa only [Metric.closedBall, dist_zero_right] using (isCompact_closedBall (0 : V) (1 : ℝ))

private theorem carrier_hessian_smul_bound (a : ℝ) (ha : 0 ≤ a) (Q : Hess n) :
    ‖a • Q‖ ≤ a * ‖Q‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg ha (norm_nonneg Q))
  intro u
  change ‖a • Q u‖ ≤ a * ‖Q‖ * ‖u‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, mul_assoc]
  exact mul_le_mul_of_nonneg_left (Q.le_opNorm u) ha

/-- Pull both input slots of the elected complex material tensor back to the
same real Euclidean frame as the physical polynomial wave. -/
def primaryHessian (H : Matrix (Fin n) (Fin n) ℂ) : Hess n :=
  let e := (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
  ((ContinuousLinearMap.compL ℝ (Xn n) (Fin n → ℝ) ℂ).flip e).comp ((materialPhaseBilinear H).comp e)

theorem primaryHessian_apply (H : Matrix (Fin n) (Fin n) ℂ) (x y : Xn n) :
    primaryHessian H x y = ∑ i,∑ j,H i j*(x i:ℂ)*(y j:ℂ) := by
  change materialPhaseBilinear H (fun i => x i) (fun j => y j)=_
  rw [materialPhaseBilinear_apply]
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem primaryHessian_symm (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.transpose=H) (x y : Xn n) :
    primaryHessian H x y=primaryHessian H y x :=
  materialPhaseBilinear_symmetric H hH _ _

theorem primaryHessian_continuousOn {P : Type*} [TopologicalSpace P] (K : Set P)
    (H : P → Matrix (Fin n) (Fin n) ℂ) (hH : ∀ i j,ContinuousOn (fun p => H p i j) K) :
    ContinuousOn (fun p => primaryHessian (H p)) K := by
  let T : (Fin n → Fin n → ℂ) →ₗ[ℝ] Hess n :=
    { toFun := fun A => primaryHessian (Matrix.of A)
      map_add' := by
        intro A B
        apply ContinuousLinearMap.ext
        intro x
        apply ContinuousLinearMap.ext
        intro y
        simp only [ContinuousLinearMap.add_apply, primaryHessian_apply, Matrix.of_apply,
          Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro r A
        apply ContinuousLinearMap.ext
        intro x
        apply ContinuousLinearMap.ext
        intro y
        simp only [RingHom.id_apply, ContinuousLinearMap.smul_apply, primaryHessian_apply,
          Matrix.of_apply, Pi.smul_apply, Complex.real_smul, Finset.mul_sum, mul_assoc] }
  have entrywise : ContinuousOn (fun p i j => H p i j) K :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => hH i j
  have linear := carrier_linear_continuous (Fin n → Fin n → ℂ) (Hess n) T
  exact linear.comp_continuousOn entrywise

def primaryDamping (H : Matrix (Fin n) (Fin n) ℂ) (Y : Xn n) : ℝ :=
  (primaryHessian H Y Y).im/2

theorem primaryPhase_bilinear (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ (Xn n))
    (z : Xn n) (d : ℝ) (x : Xn n) :
    primaryPhase H ξ z d x=(ξ (x-z):ℂ)/(d:ℂ)^2 +
      primaryHessian H (primaryOffset z d x) (primaryOffset z d x)/2 := by
  rw [primaryHessian_apply]
  simp only [primaryPhase,primaryPolynomial,primaryQuadratic_eval] <;> rfl

/-- Exact anisotropic modulus of the original carrier at the true offset. -/
theorem primaryCarrier_norm (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ (Xn n))
    (z : Xn n) (d : ℝ) (x : Xn n) :
    ‖primaryCarrier H ξ z d x‖ = Real.exp (-primaryDamping H (primaryOffset z d x)) := by
  rw [primaryCarrier,Complex.norm_exp,primaryPhase_bilinear]
  congr 1
  let Y := primaryOffset z d x
  change (Complex.I*((ξ (x-z):ℂ)/(d:ℂ)^2 + primaryHessian H Y Y/2)).re=_
  rw [show (ξ (x-z):ℂ)/(d:ℂ)^2=((ξ (x-z)/d^2:ℝ):ℂ) by push_cast <;> rfl]
  simp [primaryDamping,Complex.mul_re,div_eq_mul_inv,Y]
  exact Or.inr (Or.inl (by rw [← Complex.ofReal_pow, Complex.ofReal_im]))

/-- The smallest damping on the compact material support times its unit sphere
provides one positive floor. The statement includes the zero-dimensional
fiber, where the unit-sphere condition is vacuous. -/
theorem exists_primary_carrier_material_prices {P : Type*} [TopologicalSpace P] (K : Set P) (hk : IsCompact K)
    (H : P → Matrix (Fin n) (Fin n) ℂ) (ξ : P → StrongDual ℝ (Xn n))
    (hH : ∀ i j,ContinuousOn (fun p => H p i j) K) (hξ : ContinuousOn ξ K)
    (symm : ∀ p∈K,(H p).transpose=H p) (pos : ∀ p∈K,(phaseImaginaryWeight (H p)).PosDef) :
    ∃ C : ℝ,1≤C ∧ ∃ c : ℝ,0<c ∧ ∀ p∈K,
      1+‖ξ p‖+2*‖primaryHessian (H p)‖≤C ∧ ∀ Y : Xn n,c*‖Y‖^2 ≤ primaryDamping (H p) Y := by
  have HB := primaryHessian_continuousOn K H hH
  have normHB : ContinuousOn (fun p => ‖primaryHessian (H p)‖) K := by
    have hd : ContinuousOn (fun p => dist (primaryHessian (H p)) (0 : Hess n)) K :=
      HB.dist continuousOn_const
    simpa only [dist_eq_norm, sub_zero] using hd
  obtain ⟨B,cap⟩ := hk.bddAbove_image ((continuousOn_const.add hξ.norm).add (continuousOn_const.mul normHB) :
    ContinuousOn (fun p => 1+‖ξ p‖+2*‖primaryHessian (H p)‖) K)
  let U := K ×ˢ sphere (0:Xn n) 1
  have compact : IsCompact U := hk.prod (isCompact_sphere _ _)
  have sub : MapsTo (Prod.fst : P × Xn n → P) U K := fun _ h => h.1
  have tensor := HB.comp continuous_fst.continuousOn sub
  have damp : ContinuousOn (fun p : P × Xn n => primaryDamping (H p.1) p.2) U :=
    (Complex.continuous_im.comp_continuousOn ((tensor.clm_apply continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn)).div_const 2
  obtain ⟨c,hc,unit⟩ := compact.exists_forall_le' damp (a:=0) (by
    intro p hp
    have h := markHessianForm_definite (H p.1) (EuclideanSpace.equiv (Fin n) ℝ) (symm _ hp.1) (pos _ hp.1) p.2 (by
      intro eq
      have := hp.2
      simpa [eq] using this)
    exact half_pos h)
  refine ⟨max 1 B,le_max_left ..,c,hc,?_⟩
  intro p hp
  refine ⟨(cap ⟨p,hp,rfl⟩).trans (le_max_right ..),?_⟩
  intro Y
  by_cases zero : Y=0
  · simp [zero,primaryDamping]
  have nonzero := norm_pos_iff.mpr zero
  let u := ‖Y‖⁻¹ • Y
  have normu : ‖u‖=1 := by simp [u,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr nonzero),nonzero.ne']
  have paid := unit (p,u) ⟨hp,by simpa [Metric.mem_sphere,dist_zero_right] using normu⟩
  have back : ‖Y‖ • u = Y := by simp [u,smul_smul,nonzero.ne']
  have scale : primaryDamping (H p) Y=‖Y‖^2*primaryDamping (H p) u := by
    conv_lhs => rw [← back]
    simp only [primaryDamping,map_smul,ContinuousLinearMap.smul_apply,Complex.real_smul,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    ring
  rw [scale,mul_comm c]
  exact mul_le_mul_of_nonneg_left paid (sq_nonneg _)

private def quadraticRead (p : (Row n × Hess n) × Xn n) : ℂ :=
  Complex.exp (Complex.I*(p.1.1 p.2 + p.1.2 p.2 p.2/2))

private theorem quadraticRead_smooth :
    ContDiff ℝ ∞ (quadraticRead (n:=n)) := by
  have v : ContDiff ℝ ∞ (fun p : (Row n × Hess n) × Xn n => p.1.1 p.2) :=
    (contDiff_fst.comp contDiff_fst).clm_apply contDiff_snd
  have q : ContDiff ℝ ∞ (fun p : (Row n × Hess n) × Xn n => p.1.2 p.2 p.2) :=
    ((contDiff_snd.comp contDiff_fst).clm_apply contDiff_snd).clm_apply contDiff_snd
  exact (contDiff_const.mul (v.add (q.div_const 2))).cexp

/-- Universal price at zero of normalized complex quadratic exponentials.
Both coefficient slots lie in the fixed unit ball before the width or
observation point is selected. -/
theorem exists_unit_quadratic_carrier_price (n J : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ (L : Row n) (Q : Hess n),‖L‖≤1 → ‖Q‖≤1 → ∀ k≤J,
      ‖iteratedFDeriv ℝ k (fun u : Xn n => Complex.exp (Complex.I*(L u+Q u u/2))) 0‖≤C := by
  let K : Set (Row n × Hess n) :=
    {l : Row n | ‖l‖ ≤ (1 : ℝ)} ×ˢ {q : Hess n | ‖q‖ ≤ (1 : ℝ)}
  have compact : IsCompact K :=
    (carrier_unit_compact (Row n)).prod (carrier_unit_compact (Hess n))
  have raw (k : Fin (J+1)) : ∃ C : ℝ,∀ q∈K,‖iteratedFDeriv ℝ k.val
      (fun u : Xn n => quadraticRead (q,u)) 0‖≤C := by
    have cont := ((spatial_slice_jet_continuous quadraticRead quadraticRead_smooth k.val).comp
      (continuous_id.prodMk continuous_const : Continuous (fun q : Row n × Hess n => (q,(0:Xn n))))).norm
    obtain ⟨C,bound⟩ := compact.bddAbove_image cont.continuousOn
    exact ⟨C,fun q hq => bound ⟨q,hq,rfl⟩⟩
  choose C hC using raw
  let B := ∑ k,max 0 (C k)
  have hB : 0≤B := Finset.sum_nonneg fun _ _ => le_max_left .. 
  refine ⟨1+B,by linarith,?_⟩
  intro L Q hL hQ k hk
  let i : Fin (J+1) := ⟨k,by omega⟩
  have mem : (L,Q) ∈ K := ⟨hL,hQ⟩
  exact (hC i _ mem).trans ((le_max_right _ _).trans
    ((Finset.single_le_sum (f:=fun i => max 0 (C i)) (fun _ _ => le_max_left ..) (Finset.mem_univ i)).trans (by linarith)))

/-- The actual coefficients after translating at x and dilating the variable
by the observation width v. -/
def carrierLinearIncrement (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ (Xn n))
    (z : Xn n) (d v : ℝ) (x : Xn n) : Row n :=
  (v/d^2) • (Complex.ofRealCLM.comp ξ) + (v/d) • primaryHessian H (primaryOffset z d x)

def carrierQuadraticIncrement (H : Matrix (Fin n) (Fin n) ℂ) (d v : ℝ) : Hess n :=
  (v/d)^2 • primaryHessian H

theorem primaryCarrier_translate (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ (Xn n))
    (z : Xn n) (d v : ℝ) (symm : H.transpose=H) (x u : Xn n) :
    primaryCarrier H ξ z d (x+v • u)=primaryCarrier H ξ z d x*
      Complex.exp (Complex.I*(carrierLinearIncrement H ξ z d v x u+carrierQuadraticIncrement H d v u u/2)) := by
  let Y := primaryOffset z d x
  let B := primaryHessian H
  have dy : primaryOffset z d (x+v • u)=Y+(v/d) • u := by
    change d⁻¹ • (x+v • u-z)=d⁻¹ • (x-z)+(v/d) • u
    rw [show x+v • u-z=(x-z)+v • u by abel,smul_add,smul_smul,div_eq_mul_inv,mul_comm d⁻¹ v]
  have cross := primaryHessian_symm H symm u Y
  have shift : ξ (x+v • u-z)=ξ (x-z)+v*ξ u := by
    rw [show x+v • u-z=(x-z)+v • u by abel,map_add,map_smul,smul_eq_mul]
  rw [primaryCarrier,primaryCarrier,← Complex.exp_add]
  apply congrArg Complex.exp
  rw [primaryPhase_bilinear,primaryPhase_bilinear,dy,shift,Complex.ofReal_add,Complex.ofReal_mul]
  change Complex.I*((_+_)/(d:ℂ)^2 + B (Y+(v/d) • u) (Y+(v/d) • u)/2) = _
  simp only [carrierLinearIncrement,carrierQuadraticIncrement,map_add,map_smul,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,Complex.real_smul,
    Complex.ofReal_div,Complex.ofReal_pow]
  change _=Complex.I*((ξ (x-z):ℂ)/(d:ℂ)^2+B Y Y/2)+
    Complex.I*((((v:ℂ)/(d:ℂ)^2)*(ξ u:ℂ)+((v:ℂ)/(d:ℂ))*B Y u)+
      ((((v:ℂ)/(d:ℂ))^2)*(B u u))/2)
  change B u Y=B Y u at cross
  rw [cross]
  ring

/-- The local coordinate radius is measured from the actual two increment
operators. All estimates below also expose its source-width bound. -/
def carrierJetRadius (L : Row n) (Q : Hess n) : ℝ := 1+‖L‖+‖Q‖

private theorem jetRadius_one (L : Row n) (Q : Hess n) : 1≤carrierJetRadius L Q := by
  dsimp [carrierJetRadius]
  linarith [norm_nonneg L,norm_nonneg Q]

private theorem normalized_increment (L : Row n) (Q : Hess n) (u : Xn n) :
    let R := carrierJetRadius L Q
    quadraticRead ((R⁻¹ • L,(R⁻¹)^2 • Q), R • u) = Complex.exp (Complex.I*(L u+Q u u/2)) := by
  intro R
  have pos : 0<R := zero_lt_one.trans_le (jetRadius_one L Q)
  dsimp only [quadraticRead]
  simp only [ContinuousLinearMap.smul_apply,map_smul,Complex.real_smul,Complex.ofReal_pow,Complex.ofReal_inv]
  congr 1
  field_simp [Complex.ofReal_ne_zero.mpr pos.ne'] <;> ring

private theorem native_jet_norm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Xn n → V) (x : Xn n) (v : ℝ) (hv : 0<v) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun u => f (x+v • u)) 0‖=v^k*‖iteratedFDeriv ℝ k f x‖ := by
  let g := fun y => f (x+y)
  have e := iteratedFDeriv_slowDilation g v hv.ne' k (0:Xn n)
  change iteratedFDeriv ℝ k (fun u => f (x+v • u)) 0=_ at e
  rw [e,smul_zero,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hv.le _)]
  dsimp only [g]
  rw [iteratedFDeriv_comp_add_left,add_zero]

/-- Genuine spatial jets of the original carrier. The proof transports the
entire differentiated function through a real dilation and a fixed unit
quadratic-exponential menu. It never differentiates a pointwise norm bound. -/
theorem exists_primaryCarrier_native_price (n J : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ (Xn n)) (z : Xn n)
      (d v : ℝ),0<v → H.transpose=H → ∀ x : Xn n,∀ k≤J,
      v^k*‖iteratedFDeriv ℝ k (primaryCarrier H ξ z d) x‖ ≤ C*
        (carrierJetRadius (carrierLinearIncrement H ξ z d v x) (carrierQuadraticIncrement H d v))^k*
        Real.exp (-primaryDamping H (primaryOffset z d x)) := by
  obtain ⟨C,positive,unit⟩ := exists_unit_quadratic_carrier_price n J
  refine ⟨C,positive,?_⟩
  intro H ξ z d v hv symmetry x k hk
  let L := carrierLinearIncrement H ξ z d v x
  let Q := carrierQuadraticIncrement H d v
  let R := carrierJetRadius L Q
  have one := jetRadius_one L Q
  have hR : 0<R := zero_lt_one.trans_le one
  let l := R⁻¹ • L
  let q := R⁻¹^2 • Q
  have lsmall : ‖l‖≤1 := by
    rw [show ‖l‖=R⁻¹*‖L‖ by simp only [l,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR)]]
    rw [← div_eq_inv_mul]
    exact (div_le_one hR).mpr (by dsimp [R,carrierJetRadius]; linarith [norm_nonneg Q])
  have qsmall : ‖q‖≤1 := by
    have hsq : (0 : ℝ) ≤ (R⁻¹)^2 := sq_nonneg (R⁻¹)
    refine (carrier_hessian_smul_bound ((R⁻¹)^2) hsq Q).trans ?_
    rw [show R⁻¹^2=(R^2)⁻¹ by simp,← div_eq_inv_mul]
    apply (div_le_one (pow_pos hR _)).mpr
    have qR : ‖Q‖≤R := by dsimp [R,carrierJetRadius]; linarith [norm_nonneg L]
    exact qR.trans (by nlinarith [mul_nonneg hR.le (sub_nonneg.mpr one)])
  let g := fun u : Xn n => quadraticRead ((l,q),u)
  have sg : ContDiff ℝ ∞ g := quadraticRead_smooth.comp (contDiff_const.prodMk contDiff_id)
  have moved : (fun u => primaryCarrier H ξ z d (x+v • u)) =
      fun u => primaryCarrier H ξ z d x • g (R • u) := by
    funext u
    rw [primaryCarrier_translate H ξ z d v symmetry]
    change _=primaryCarrier H ξ z d x * quadraticRead ((R⁻¹ • L,R⁻¹^2 • Q),R • u)
    rw [normalized_increment]
  have paid := unit l q lsmall qsmall k hk
  have gd : ContDiff ℝ ∞ (fun u : Xn n => g (R • u)) := sg.comp (contDiff_id.const_smul R)
  have sc := iteratedFDeriv_const_smul_apply' (a:=primaryCarrier H ξ z d x)
    ((gd.contDiffAt (x:=0)).of_le (show (k:ℕ∞ω)≤∞ by simp))
  have scaled : ‖iteratedFDeriv ℝ k (fun u => g (R • u)) 0‖=R^k*‖iteratedFDeriv ℝ k g 0‖ := by
    simpa only [zero_add] using native_jet_norm g 0 R hR k
  rw [← native_jet_norm _ x v hv k,moved,sc,norm_smul,primaryCarrier_norm,scaled]
  change _ ≤ C*R^k*_
  calc
    _ ≤ Real.exp (-primaryDamping H (primaryOffset z d x))*(R^k*C) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left paid (pow_nonneg hR.le _)) (Real.exp_pos _).le
    _ = _ := by ring

private theorem point_table {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : ℕ) (v : {r:ℝ // 0<r}) (O : Set (Xn n)) (x : Xn n) (f : Xn n → V) (C : ℝ)
    (smooth : ContDiffOn ℝ ∞ f O) (nonneg : 0≤C)
    (paid : ∀ k≤J,(v:ℝ)^k*‖iteratedFDeriv ℝ k f x‖≤C) :
    ForcingJet J v O {x} f C := by
  refine ⟨smooth,smooth.of_le (by simp),nonneg,?_⟩
  intro k hk y hy
  have same : y=x := mem_singleton_iff.mp hy
  subst y
  exact paid k hk

private theorem wave_smoothOn {T : Type*} (t : ℂ) (vs : List T) (O : Set (Xn n)) (f : T → Xn n → ℂ)
    (smooth : ∀ s ∈ vs,ContDiffOn ℝ ∞ (f s) O) :
    ContDiffOn ℝ ∞ (fun x => waveValue t (fun s => f s x) vs) O := by
  induction vs with
  | nil => exact contDiffOn_const
  | cons a rest ih =>
    exact ((smooth a (List.mem_cons_self ..)).const_smul _).add (ih (fun b h => smooth b (List.mem_cons_of_mem _ h)))

variable {κ ν : Type*} [Fintype κ] [Fintype ν]
private abbrev Coln (n : ℕ) (ν : Type*) := ν → MvPolynomial (Fin n) ℂ

theorem observedStress_wave_smoothOn (m : ℝ) (H : Matrix (Fin n) (Fin n) ℂ) (z : Xn n) (d w : ℝ)
    (hm : 0<m) (hd : 0<d) (O : Set (Xn n)) (car conn : Xn n → Matrix κ ν ℂ) (dir : Fin n → Xn n → Matrix κ ν ℂ)
    (sc : ∀ a j,ContDiffOn ℝ ∞ (fun y => car y a j) O) (sg : ∀ a j,ContDiffOn ℝ ∞ (fun y => conn y a j) O)
    (sd : ∀ i a j,ContDiffOn ℝ ∞ (fun y => dir i y a j) O) (vs : List (Coln n ν)) (a : κ) :
    ContDiffOn ℝ ∞ (fun y => (w:ℂ)*waveValue (d:ℂ)
      (fun f => observedStress m d H z (primaryNormalized m z d y) car conn dir f a) vs) O := by
  apply contDiffOn_const.mul
  apply wave_smoothOn
  intro f _
  have row (M : Xn n → Matrix κ ν ℂ) (reg : ∀ j,ContDiffOn ℝ ∞ (fun y => M y a j) O) (p : Coln n ν) :
      ContDiffOn ℝ ∞ (fun y => (M y *ᵥ fun j => primaryAmplitude m z d (p j) y) a) O := by
    change ContDiffOn ℝ ∞ (fun y => ∑ j,M y a j*primaryAmplitude m z d (p j) y) O
    exact ContDiffOn.sum (fun j _ => (reg j).mul (primaryAmplitude_smooth m z d (p j)).contDiffOn)
  have carrier := row car (sc a) f
  have connection := row conn (sg a) f
  have directional (i : Fin n) := row (dir i) (sd i a) (fun j => envelopeRow m H i (f j))
  have h := (((contDiffOn_const (c:=Complex.I)).mul carrier).add
    ((contDiffOn_const (c:=(d:ℂ))).mul (ContDiffOn.sum (s:=Finset.univ) (fun i _ => directional i)))).add
    ((contDiffOn_const (c:=(d:ℂ)^2)).mul connection)
  apply h.congr
  intro y _
  unfold observedStress
  change Complex.I*(car (primaryObserver m z d (primaryNormalized m z d y)) *ᵥ _) a+
    (d:ℂ)*(∑ i,(dir i (primaryObserver m z d (primaryNormalized m z d y)) *ᵥ _) a)+
    (d:ℂ)^2*(conn (primaryObserver m z d (primaryNormalized m z d y)) *ᵥ _) a = _
  rw [primaryObserver_normalized m z d hm hd] <;> rfl

/-- Restore the original non-unit-modulus carrier on the actual observed
wave. The only stress data are the three separately measured source
matrices, the original coefficient cancellations, and the polynomial
column purchase. The derivative estimate for the combined residual is
constructed by the Taylor integral, prior to the carrier product. -/
theorem exists_modulated_stress_native_price (n J : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ (S : ℕ) (m : ℝ) (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ (Xn n))
      (z x : Xn n) (v d b : {r:ℝ // 0<r}) (w : {r:ℝ // 0≤r}),
      0<m → H.transpose=H → (d:ℝ)≤b → (v:ℝ)≤d → ∀ (O : Set (Xn n)),IsOpen O →
      ∀ (car conn : Xn n → Matrix κ ν ℂ) (dir : Fin n → Xn n → Matrix κ ν ℂ),
      (∀ a j,ContDiffOn ℝ ∞ (fun y => car y a j) O) → (∀ a j,ContDiffOn ℝ ∞ (fun y => conn y a j) O) →
      (∀ i a j,ContDiffOn ℝ ∞ (fun y => dir i y a j) O) →
      ∀ (C₀ F : ℝ),0≤C₀ → 0≤F → ∀ vs : List (Coln n ν),vs.length=S+1 →
      CoefficientsVanish (stressOperators m H z car conn dir) vs →
      let B := primaryNormalized m z d x
      let l := (Real.sqrt (2*m))⁻¹
      let U := C₀*(max 1 |l|)^J*(observerGrowth m J B)^(S+1)
      let «D» := ((n:ℝ)+2)*((Fintype.card ν:ℝ)*((2:ℝ)^J*U*F))
      let M := (max 1 (Real.sqrt (2*m)))^J*(((w:ℝ)*((d:ℝ)/(b:ℝ))^S)*((d:ℝ)*(S+1)*«D»))
      let R := carrierJetRadius (carrierLinearIncrement H ξ z d v x) (carrierQuadraticIncrement H d v)
      (∀ t ∈ Icc (0:ℝ) 1,z+(t*(d:ℝ)*l) • B∈O) →
      (∀ s≤S,SegmentRawRows m (fun y => Complex.I • car y) z B d b J (s+1) s C₀) →
      (∀ s≤S,∀ i,SegmentRawRows m (dir i) z B d b J s s C₀) →
      (∀ s≤S,SegmentRawRows m conn z B d b J (s-1) (max 1 s) C₀) →
      (∀ p ∈ normalizeHistory ((b:ℝ):ℂ) vs,∀ j,
        SpatialObserverJet J B (fun y => MvPolynomial.eval (fun i => (y i:ℂ)) (p j)) F ∧
        ∀ i,SpatialObserverJet J B (fun y => MvPolynomial.eval (fun i => (y i:ℂ)) (envelopeRow m H i (p j))) F) →
      ∀ a k,k≤J → (v:ℝ)^k*‖iteratedFDeriv ℝ k (fun y => primaryCarrier H ξ z d y*
        (((w:ℝ):ℂ)*waveValue ((d:ℝ):ℂ)
          (fun f => observedStress m d H z (primaryNormalized m z d y) car conn dir f a) vs)) x‖ ≤
        (2:ℝ)^J*(C*R^J*Real.exp (-primaryDamping H (primaryOffset z d x)))*M := by
  obtain ⟨C,hC,raw⟩ := exists_primaryCarrier_native_price n J
  refine ⟨C,hC,?_⟩
  intro S m H ξ z x v d b w hm symmetry small vn O op car conn dir sc sg sd C₀ F hC₀ hF vs len cancel B l U «D» M R track ca di ga amp a
  let A := (Real.sqrt (2*m)/(d:ℝ)) • ContinuousLinearMap.id ℝ (Xn n)
  let q₀ := -(A z)
  have coord (y : Xn n) : q₀+A y=primaryNormalized m z d y := by
    rw [primaryNormalized_eq,smul_sub]
    change -((Real.sqrt (2*m)/(d:ℝ)) • z)+(Real.sqrt (2*m)/(d:ℝ)) • y=_
    abel
  have bought := local_wave_physical_jet J S m H z x q₀ A v d b small w O op car conn dir sc sg sd
    C₀ F hC₀ hF vs len cancel
  simp only [coord] at bought
  have prof := bought track ca di ga amp a
  have inside : x∈O := by
    have hx := track 1 (by simp)
    rw [one_mul] at hx
    change primaryObserver m z d (primaryNormalized m z d x)∈O at hx
    rwa [primaryObserver_normalized m z d hm d.property] at hx
  let g := fun y => ((w:ℝ):ℂ)*waveValue ((d:ℝ):ℂ)
    (fun f => observedStress m d H z (primaryNormalized m z d y) car conn dir f a) vs
  have growth : 0≤observerGrowth m J B := by unfold observerGrowth; positivity
  have hD : 0≤«D» := by dsimp only [«D»,U]; positivity
  have tailpos : 0≤((w:ℝ)*((d:ℝ)/(b:ℝ))^S)*((d:ℝ)*(S+1)*«D») :=
    mul_nonneg (mul_nonneg w.property (pow_nonneg (div_nonneg d.property.le b.property.le) _))
      (mul_nonneg (mul_nonneg d.property.le (by positivity)) hD)
  have hM : 0≤M := mul_nonneg (pow_nonneg (zero_le_one.trans (le_max_left ..)) _) tailpos
  have fee := point_table J v O x g M (observedStress_wave_smoothOn m H z d w hm d.property O car conn dir sc sg sd vs a)
    hM (fun k hk => (prof k hk).trans (mul_le_mul_of_nonneg_right (native_spatial_dilation_price m J d v vn) tailpos))
  let T := C*R^J*Real.exp (-primaryDamping H (primaryOffset z d x))
  have r1 : 1≤R := jetRadius_one _ _
  have co := point_table J v O x (primaryCarrier H ξ z d) T (primaryCarrier_smooth H ξ z d).contDiffOn
    (mul_nonneg (mul_nonneg hC.le (pow_nonneg (zero_le_one.trans r1) _)) (Real.exp_pos _).le) (fun k hk =>
      (raw H ξ z d v v.property symmetry x k hk).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r1 hk) hC.le) (Real.exp_pos _).le))
  have both := ForcingJet.bilinear op (singleton_subset_iff.mpr inside) (ContinuousLinearMap.mul ℝ ℂ)
    (ContinuousLinearMap.opNorm_mul_le ℝ ℂ) co fee
  intro k hk
  exact both.budget.2.2 k hk x (mem_singleton x)

/-- Source costs for the actual carrier, with no d-dependent constant. The
real dual term is at wavelength d², the translated Hessian at width d. -/
theorem carrierJetRadius_source (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ (Xn n)) (z : Xn n)
    (d v : ℝ) (hd : 0<d) (hv : 0≤v) (x : Xn n) :
    carrierJetRadius (carrierLinearIncrement H ξ z d v x) (carrierQuadraticIncrement H d v) ≤
      1+(v/d^2)*‖ξ‖+(v/d)*‖primaryHessian H‖*‖primaryOffset z d x‖+
        (v/d)^2*‖primaryHessian H‖ := by
  let B := primaryHessian H
  let Y := primaryOffset z d x
  have cξ : ‖Complex.ofRealCLM.comp ξ‖ ≤ ‖ξ‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro y
    change ‖(ξ y:ℂ)‖≤_
    simpa only [Complex.norm_real] using ξ.le_opNorm y
  have r : 0≤v/d := div_nonneg hv hd.le
  have r' : 0≤v/d^2 := div_nonneg hv (sq_nonneg _)
  have a := norm_add_le ((v/d^2) • (Complex.ofRealCLM.comp ξ)) ((v/d) • B Y)
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg r,abs_of_nonneg r'] at a
  have e : ‖carrierQuadraticIncrement H d v‖ ≤ (v/d)^2*‖B‖ :=
    carrier_hessian_smul_bound ((v/d)^2) (sq_nonneg (v/d)) B
  have v1 := mul_le_mul_of_nonneg_left cξ r'
  have v2 := mul_le_mul_of_nonneg_left (B.le_opNorm Y) r
  dsimp only [carrierJetRadius]
  refine (add_le_add (le_refl (1 + ‖carrierLinearIncrement H ξ z d v x‖)) e).trans ?_
  change 1+‖(v/d^2) • (Complex.ofRealCLM.comp ξ)+(v/d) • B Y‖+_ ≤
    1+_*‖ξ‖+_*‖B‖*‖Y‖+_ 
  linarith [show (v/d)*(‖B‖*‖Y‖)=(v/d)*‖B‖*‖Y‖ by ring]

theorem carrierJetRadius_of_native_width (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ (Xn n))
    (z : Xn n) (d v : ℝ) (hd : 0<d) (hv : 0≤v) (small : d≤1) (native : v≤d^2) (x : Xn n) (A : ℝ)
    (budget : 1+‖ξ‖+2*‖primaryHessian H‖≤A) :
    carrierJetRadius (carrierLinearIncrement H ξ z d v x) (carrierQuadraticIncrement H d v) ≤
      A*(1+‖primaryOffset z d x‖) := by
  let b := ‖primaryHessian H‖
  let y := ‖primaryOffset z d x‖
  have r2 : v/d^2≤1 := (div_le_one (pow_pos hd _)).2 native
  have r1 : v/d≤1 := (div_le_one hd).2 (native.trans (by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr small)]))
  have r0 : 0≤v/d := div_nonneg hv hd.le
  have r3 : (v/d)^2≤1 := pow_le_one₀ r0 r1
  have b0 : 0≤b := norm_nonneg (primaryHessian H)
  have y0 : 0≤y := norm_nonneg (primaryOffset z d x)
  have ba : b≤A := by dsimp only [b] at *; linarith [norm_nonneg ξ]
  apply (carrierJetRadius_source H ξ z d v hd hv x).trans
  calc
    _ ≤ 1+‖ξ‖+b*y+b := by
      change 1+(v/d^2)*‖ξ‖+(v/d)*b*y+(v/d)^2*b≤_
      exact add_le_add (add_le_add (add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg ξ) r2))
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left b0 r1) y0)) (mul_le_of_le_one_left b0 r3)
    _ ≤ A*(1+y) := by
      change 1+‖ξ‖+2*b≤A at budget
      nlinarith [mul_le_mul_of_nonneg_right ba y0]

/-- A whole compact family buys any offset moment of the original carrier
and all its v-weighted physical jets. Arbitrary offsets and d follow after
the single material purchase. -/
theorem exists_compact_primaryCarrier_moments {P : Type*} [TopologicalSpace P] (K : Set P) (hk : IsCompact K)
    (H : P → Matrix (Fin n) (Fin n) ℂ) (ξ : P → StrongDual ℝ (Xn n))
    (hH : ∀ i j,ContinuousOn (fun p => H p i j) K) (hξ : ContinuousOn ξ K)
    (symm : ∀ p∈K,(H p).transpose=H p) (pos : ∀ p∈K,(phaseImaginaryWeight (H p)).PosDef) (J N : ℕ) :
    ∃ c : ℝ,0<c ∧ ∃ B : ℝ,0<B ∧ ∀ p∈K,∀ z x : Xn n,∀ d v : ℝ,0<d → d≤1 → 0<v → v≤d^2 →
      ∀ k≤J,(1+‖primaryOffset z d x‖)^N*(v^k*‖iteratedFDeriv ℝ k (primaryCarrier (H p) (ξ p) z d) x‖) ≤
        B*Real.exp (-c*‖primaryOffset z d x‖^2) := by
  obtain ⟨A,ha,c,hc,purchased⟩ := exists_primary_carrier_material_prices K hk H ξ hH hξ symm pos
  obtain ⟨C,hC,carrier⟩ := exists_primaryCarrier_native_price n J
  let M := ((J+N).factorial:ℝ)*Real.exp (1+1/(2*c))
  have hm : 0<M := mul_pos (by positivity) (Real.exp_pos _)
  refine ⟨c/2,half_pos hc,C*A^J*M,mul_pos (mul_pos hC (pow_pos (zero_lt_one.trans_le ha) _)) hm,?_⟩
  intro p hp z x d v hd small hv native k hh
  let Y := primaryOffset z d x
  let R := carrierJetRadius (carrierLinearIncrement (H p) (ξ p) z d v x) (carrierQuadraticIncrement (H p) d v)
  have paid := purchased p hp
  have bound := carrierJetRadius_of_native_width (H p) (ξ p) z d v hd hv.le small native x A paid.1
  have oneR := jetRadius_one (carrierLinearIncrement (H p) (ξ p) z d v x) (carrierQuadraticIncrement (H p) d v)
  have powR : R^k ≤ A^J*(1+‖Y‖)^J := by
    rw [← mul_pow]
    exact (pow_le_pow_right₀ oneR hh).trans (pow_le_pow_left₀ (zero_le_one.trans oneR) bound _)
  have gauss := Real.exp_le_exp.mpr (neg_le_neg (paid.2 Y))
  have absorb := GaussianPrimary.absorb_gaussian_power (J+N) hc ‖Y‖ (norm_nonneg _)
  have full := (carrier (H p) (ξ p) z d v hv (symm p hp) x k hh).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left powR hC.le) gauss (Real.exp_pos _).le
      (mul_nonneg hC.le (mul_nonneg (pow_nonneg (zero_le_one.trans ha) _) (pow_nonneg (by positivity) _))))
  calc
    _ ≤ (1+‖Y‖)^N*(C*(A^J*(1+‖Y‖)^J)*Real.exp (-(c*‖Y‖^2))) :=
      mul_le_mul_of_nonneg_left full (pow_nonneg (by positivity) _)
    _ = C*A^J*((1+‖Y‖)^(J+N)*Real.exp (-c*‖Y‖^2)) := by rw [pow_add,neg_mul]; ring
    _ ≤ C*A^J*(M*Real.exp (-(c/2)*‖Y‖^2)) :=
      mul_le_mul_of_nonneg_left absorb (mul_nonneg hC.le (pow_nonneg (zero_le_one.trans ha) _))
    _ = _ := by ring

/-- Return a normalized Cauchy list to its original coefficient powers
in the physical chart. The j-th coefficient carries the surviving ratio
(d/b)^j; no sum with unscaled C_j is priced by itself. -/
theorem finite_covector_amplitude_jet (m : ℝ) (z x : Xn n) (v d b : {r:ℝ // 0<r}) (small : (d:ℝ)≤b)
    (native : (v:ℝ)≤d) (J : ℕ) (F : ℝ) (hf : 0≤F) (vs : List (Coln n (Fin n))) (i : Fin n)
    (amp : ∀ p ∈ normalizeHistory ((b:ℝ):ℂ) vs,
      SpatialObserverJet J (primaryNormalized m z d x) (fun y => MvPolynomial.eval (fun j => (y j:ℂ)) (p i)) F) :
    ForcingJet J v univ {x} (fun y => waveValue ((d:ℝ):ℂ) (fun p => primaryAmplitude m z d (p i) y) vs)
      (vs.length*((max 1 (Real.sqrt (2*m)))^J*F)) := by
  let A := (Real.sqrt (2*m)/(d:ℝ)) • ContinuousLinearMap.id ℝ (Xn n)
  let q₀ := -(A z)
  let M := (max 1 (Real.sqrt (2*m)))^J*F
  have pos : 0≤M := mul_nonneg (pow_nonneg (zero_le_one.trans (le_max_left ..)) _) hf
  have coord (y : Xn n) : q₀+A y=primaryNormalized m z d y := by
    rw [primaryNormalized_eq,smul_sub]
    change -((Real.sqrt (2*m)/(d:ℝ)) • z)+(Real.sqrt (2*m)/(d:ℝ)) • y=_
    abel
  induction vs with
  | nil =>
    simp only [waveValue,List.length_nil,Nat.cast_zero,zero_mul]
    change ForcingJet J v univ {x} (0 : Xn n → ℂ) 0
    exact ForcingJet.zero
  | cons f rest ih =>
    let r := ((b:ℝ):ℂ)^rest.length
    have head := amp (r • f) (List.mem_cons_self ..)
    rw [← coord x] at head
    have physical := spatial_jet_in_physical_coordinates q₀ x A v _ F head
    simp only [coord] at physical
    let ff := fun y => primaryAmplitude m z d ((r • f) i) y
    have first := point_table J v univ x ff M (primaryAmplitude_smooth m z d ((r • f) i)).contDiffOn pos
      (fun k hk => (physical k hk).trans (mul_le_mul_of_nonneg_right (native_spatial_dilation_price m J d v native) hf))
    have ratio : 0≤(d:ℝ)/(b:ℝ) := div_nonneg d.property.le b.property.le
    have le1 := pow_le_one₀ ratio ((div_le_one b.property).2 small) (n:=rest.length)
    let t := ((d:ℝ)/(b:ℝ))^rest.length
    have pay := (ForcingJet.scale isOpen_univ (subset_univ _) t first).increase (mul_le_of_le_one_left pos
      (show |t|≤1 by rw [abs_of_nonneg (pow_nonneg ratio _)]; exact le1))
    have tail := ih (fun p hp => amp p (List.mem_cons_of_mem _ hp))
    have both := ForcingJet.add isOpen_univ (subset_univ _) pay tail
    apply ForcingJet.congr isOpen_univ (subset_univ _) (both.increase (le_of_eq (by simp only [List.length_cons,Nat.cast_add,Nat.cast_one]; ring)))
    intro y _
    simp only [waveValue,Pi.add_apply,Pi.smul_apply,ff,primaryAmplitude,MvPolynomial.smul_eq_C_mul,map_mul,MvPolynomial.eval_C,
      t,r,Complex.real_smul,Complex.ofReal_pow,Complex.ofReal_div,smul_eq_mul,div_pow]
    field_simp [pow_ne_zero rest.length (Complex.ofReal_ne_zero.mpr b.property.ne')] <;> ring

/-- Transfer the compact cutoff's actual derivative to the original physical
chart. Its leading cost is rho/d; the remaining powers of v*rho/d are at
most one. The constant was purchased before all three scales. -/
theorem exists_native_cutoff_first_price (χ : Xn n → ℝ) (compact : HasCompactSupport χ) (smooth : ContDiff ℝ ∞ χ) (J : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ (z x : Xn n) (v d : {r:ℝ // 0<r}), (v:ℝ)≤d →
      ∀ ρ ∈ Icc (0:ℝ) 1,ForcingJet J v univ {x}
        (fderiv ℝ (fun y => χ (ρ • primaryOffset z d y))) ((ρ/(d:ℝ))*C) := by
  obtain ⟨C,buy⟩ := growingPrimary_cutoff_price χ compact smooth (J+1)
  refine ⟨C,C.property,?_⟩
  intro z x v d vn ρ hρ
  let α := ρ/(d:ℝ)
  have a : 0≤α := div_nonneg hρ.1 d.property.le
  have small : (v:ℝ)*α≤1 := by
    calc
      _ ≤ (d:ℝ)*α := mul_le_mul_of_nonneg_right vn a
      _ = ρ := by dsimp [α]; field_simp [d.property.ne']
      _ ≤ 1 := hρ.2
  have s : ContDiff ℝ ∞ (fun y => χ (ρ • primaryOffset z d y)) :=
    smooth.comp (((contDiff_id.sub contDiff_const).const_smul (d:ℝ)⁻¹).const_smul ρ)
  apply point_table J v univ x _ _ (s.fderiv_right (by simp)).contDiffOn (mul_nonneg a C.property)
  intro k hk
  rw [norm_iteratedFDeriv_fderiv]
  by_cases zero : ρ=0
  · subst ρ
    simp only [zero_smul,iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) _,Pi.zero_apply,norm_zero,mul_zero,zero_div,zero_mul]
    exact mul_nonneg a C.property
  have hα : α≠0 := div_ne_zero zero d.property.ne'
  let y := x-z
  have eq : (fun p => χ (ρ • primaryOffset z d p)) = fun p => (χ ∘ slowDilation α hα) (p-z) := by
    funext p
    simp only [primaryOffset,smul_smul,Function.comp_apply,slowDilation_apply,α,div_eq_mul_inv]
  rw [eq,iteratedFDeriv_comp_sub (𝕜:=ℝ),iteratedFDeriv_slowDilation,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg a _)]
  have known := (buy 1 (by simp) univ).budget.2.2 (k+1) (by omega) (α • y) (mem_univ _)
  have cap : ‖iteratedFDeriv ℝ (k+1) χ (α • y)‖≤C := by
    change (1:ℝ)^(k+1)*‖iteratedFDeriv ℝ (k+1) (fun u => χ ((1:ℝ) • u)) (α • y)‖≤C at known
    simpa only [one_pow,one_mul,one_smul] using known
  change (v:ℝ)^k*(α^(k+1)*‖iteratedFDeriv ℝ (k+1) χ (α • y)‖)≤_
  calc
    _ ≤ (v:ℝ)^k*(α^(k+1)*C) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left cap (pow_nonneg a _)) (pow_nonneg v.property.le _)
    _ = ((v:ℝ)*α)^k*(α*C) := by rw [mul_pow,pow_succ]; ring
    _ ≤ α*C := mul_le_of_le_one_left (mul_nonneg a C.property) (pow_le_one₀ (mul_nonneg v.property.le a) small)

/-- Apply the C56 commutator to the selected real or imaginary projection
of the original complex covector. Every nonzero jet of the commutator occurs
outside the true cutoff plateau. The finite column budget is evaluated at
the same observer; any further polynomial growth can be paid by buying a
larger offset moment of the carrier. -/
theorem exists_finite_covector_cutoff_tail {P S : Type*} [TopologicalSpace P]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (K : Set P) (hk : IsCompact K) (H : P → Matrix (Fin n) (Fin n) ℂ) (ξ : P → StrongDual ℝ (Xn n))
    (hH : ∀ i j,ContinuousOn (fun p => H p i j) K) (hξ : ContinuousOn ξ K)
    (symm : ∀ p∈K,(H p).transpose=H p) (pos : ∀ p∈K,(phaseImaginaryWeight (H p)).PosDef)
    (j : S ≃ₗ[ℝ] SymmetricSquare (Xn n)) (part : ℂ →L[ℝ] ℝ)
    (χ : Xn n → ℝ) (compact : HasCompactSupport χ) (smooth : ContDiff ℝ ∞ χ)
    (plateau : ∀ y : Xn n,‖y‖<1 → χ y=1) (J N : ℕ) :
    ∃ c : ℝ,0<c ∧ ∃ B : ℝ,0<B ∧ ∃ a : ℝ,0≤a ∧ ∀ p∈K,∀ (m : ℝ) (z x : Xn n)
      (v d b : {r:ℝ // 0<r}),(d:ℝ)≤1 → (v:ℝ)≤(d:ℝ)^2 → (d:ℝ)≤b →
      ∀ ρ ∈ Icc (0:ℝ) 1,∀ vs : List (Coln n (Fin n)),∀ F : ℝ,0≤F →
      (∀ f ∈ normalizeHistory ((b:ℝ):ℂ) vs,∀ i,SpatialObserverJet J (primaryNormalized m z d x)
        (fun y => MvPolynomial.eval (fun t => (y t:ℂ)) (f i)) F) →
      let Y := primaryOffset z d x
      let cov := finitePrimaryCovector m (H p) (ξ p) z d vs
      let original := fun y => ∑ i,part (cov y i) • EuclideanSpace.basisFun (Fin n) ℝ i
      let M := vs.length*((max 1 (Real.sqrt (2*m)))^J*F)
      let C := (d:ℝ)^4*((2:ℝ)^J*(ρ^N*B*Real.exp (-c*‖Y‖^2))*M)
      let synthesis := ∑ i,‖((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.basisFun (Fin n) ℝ i)).comp part‖*C
      ∀ k≤J,(v:ℝ)^k*‖iteratedFDeriv ℝ k (cutoffStress j (fun y => χ (ρ • primaryOffset z d y)) original) x‖ ≤
        ‖integerFeedbackStressRead j‖*((2:ℝ)^J*((ρ/(d:ℝ))*a)*synthesis) := by
  obtain ⟨c,hc,B,hB,moments⟩ := exists_compact_primaryCarrier_moments K hk H ξ hH hξ symm pos J N
  obtain ⟨a,ha,cut⟩ := exists_native_cutoff_first_price χ compact smooth J
  refine ⟨c,hc,B,hB,a,ha,?_⟩
  intro p hp m z x v d b hsmall hn db ρ hρ vs F hf amplitude Y cov original M C synthesis k hk'
  have hr : 0≤ρ := hρ.1
  have vn : (v:ℝ)≤d := hn.trans (by nlinarith [mul_nonneg d.property.le (sub_nonneg.mpr hsmall)])
  let θ := fun y => χ (ρ • primaryOffset z d y)
  have cs : Continuous (fun y : Xn n => ρ • primaryOffset z d y) :=
    ((continuous_id.sub continuous_const).const_smul (d:ℝ)⁻¹).const_smul ρ
  by_cases inner : ‖ρ • Y‖<1
  · have «near» : ∀ᶠ y in 𝓝 x,‖ρ • primaryOffset z d y‖<1 := cs.norm.continuousAt.eventually_lt continuousAt_const inner
    have off : cutoffStress j θ original =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [«near»] with y hy
      apply cutoffStress_constant_germ j θ original
      exact (cs.norm.continuousAt.eventually_lt continuousAt_const hy).mono (fun u hu => plateau _ hu)
    change (v:ℝ)^k*‖iteratedFDeriv ℝ k (cutoffStress j θ original) x‖≤_
    rw [(off.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero]
    have hC : 0≤C := by
      dsimp only [C,M]; positivity
    have syn : 0≤synthesis := Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) hC
    exact mul_nonneg (norm_nonneg (integerFeedbackStressRead j))
      (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (div_nonneg hρ.1 d.property.le) ha)) syn)
  · have thick : 1≤ρ*(1+‖Y‖) := by
      have h : 1≤ρ*‖Y‖ := by simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hρ.1] using le_of_not_gt inner
      nlinarith [hρ.1]
    let G := ρ^N*B*Real.exp (-c*‖Y‖^2)
    have gpos : 0≤G := mul_nonneg (mul_nonneg (pow_nonneg hρ.1 _) hB.le) (Real.exp_pos _).le
    have phase := point_table J v univ x (primaryCarrier (H p) (ξ p) z d) G
      (primaryCarrier_smooth ..).contDiffOn gpos (fun t ht => by
        let V := (v:ℝ)^t*‖iteratedFDeriv ℝ t (primaryCarrier (H p) (ξ p) z d) x‖
        have nz : 0≤V := mul_nonneg (pow_nonneg v.property.le _) (norm_nonneg _)
        have col := moments p hp z x d v d.property hsmall v.property hn t ht
        calc
          V ≤ (ρ*(1+‖Y‖))^N*V := le_mul_of_one_le_left nz (one_le_pow₀ thick)
          _ = ρ^N*((1+‖Y‖)^N*V) := by rw [mul_pow]; ring
          _ ≤ ρ^N*(B*Real.exp (-c*‖Y‖^2)) := mul_le_mul_of_nonneg_left col (pow_nonneg hρ.1 _)
          _ = G := by dsimp [G]; ring)
    have scalar (i : Fin n) : ForcingJet J v univ {x} (fun y => cov y i) C := by
      have actual := finite_covector_amplitude_jet m z x v d b db vn J F hf vs i (fun f h => amplitude f h i)
      have product := ForcingJet.bilinear isOpen_univ (subset_univ _) (ContinuousLinearMap.mul ℝ ℂ)
        (ContinuousLinearMap.opNorm_mul_le ℝ ℂ) phase actual
      have scale := ForcingJet.scale isOpen_univ (subset_univ _) ((d:ℝ)^4) product
      apply ForcingJet.congr isOpen_univ (subset_univ _)
        (scale.increase (le_of_eq (by rw [abs_of_nonneg (pow_nonneg d.property.le _)])))
      intro y _
      change finitePrimaryCovector m (H p) (ξ p) z d vs y i = _
      rw [finitePrimaryCovector_apply]
      simp only [Pi.smul_apply,Complex.real_smul,Complex.ofReal_pow,ContinuousLinearMap.mul_apply',primaryAmplitude,mul_assoc]
    let L := fun i : Fin n => ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.basisFun (Fin n) ℝ i)).comp part
    have real := ForcingJet.sum isOpen_univ (subset_univ _) Finset.univ (fun i y => L i (cov y i))
      (fun i => ‖L i‖*C) (fun i _ => ForcingJet.linear isOpen_univ (subset_univ _) (L i) (scalar i))
    have result := cutoffStress_jet j θ original J v univ {x} isOpen_univ (subset_univ _)
      ((ρ/(d:ℝ))*a) synthesis (cut z x v d vn ρ hρ) real
    exact result.budget.2.2 k hk' x (mem_singleton x)

end CriticalEmbedding.Endpoint.PrimaryGaussianTransport
