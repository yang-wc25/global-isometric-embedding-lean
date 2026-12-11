import CriticalEmbedding.Endpoint.PrimaryCarrierJetBudget
import CriticalEmbedding.Endpoint.NativeWhitenedTransport

/-!
# Native prices for the original finite primary stress

The covector has the position factor d⁴. After one physical derivative the
common factor in the three stress matrices is d². The price below retains
this factor, the modulus of the original exponential, and the Taylor
cancellations of the same ordered polynomial list. The last spatial change
of variables is a real coframe at a fixed marked site.
-/

noncomputable section
open Set Filter Matrix MvPolynomial Bundle Manifold
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Matrix ComplexOrder
namespace CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Convergence CriticalEmbedding.Installation CriticalEmbedding.Phase1
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {κ : Type*} [Fintype κ]
local notation "X₀" => E n
local notation "Y₀" => E (criticalDim n)
local notation "I₀" => Fin n
local notation "e₀" => EuclideanSpace.basisFun I₀ ℝ
local notation "Pos" => {r : ℝ // 0<r}
local notation "Col₀" => Fin n → MvPolynomial (Fin n) ℂ

/-- Three independently differentiated arrays in the first order covariant
operator. The spatial variable is shared by every row. -/
structure PrimaryStressArrays (n : ℕ) (κ : Type*) where
  carrier : E n → Matrix κ (Fin n) ℂ
  connection : E n → Matrix κ (Fin n) ℂ
  direction : Fin n → E n → Matrix κ (Fin n) ℂ

namespace PrimaryStressArrays

def Regular (T : PrimaryStressArrays n κ) (O : Set X₀) : Prop :=
  (∀ a i, ContDiffOn ℝ ∞ (fun y => T.carrier y a i) O) ∧
  (∀ a i, ContDiffOn ℝ ∞ (fun y => T.connection y a i) O) ∧
  (∀ l a i, ContDiffOn ℝ ∞ (fun y => T.direction l y a i) O)

def Segment (T : PrimaryStressArrays n κ) (J s : ℕ) (m : ℝ) (z Y : X₀) (d b C : ℝ) : Prop :=
  (∀ j≤s, SegmentRawRows m (fun y => Complex.I • T.carrier y) z Y d b J (j+1) j C) ∧
  (∀ j≤s, ∀ i, SegmentRawRows m (T.direction i) z Y d b J j j C) ∧
  (∀ j≤s, SegmentRawRows m T.connection z Y d b J (j-1) (max 1 j) C)

def operators (T : PrimaryStressArrays n κ) (m : ℝ) (H : Matrix I₀ I₀ ℂ) (z : X₀) :=
  stressOperators m H z T.carrier T.connection T.direction

def modulated (T : PrimaryStressArrays n κ) (m : ℝ) (H : Matrix I₀ I₀ ℂ)
    (ξ : StrongDual ℝ X₀) (z : X₀) (d : ℝ) (vs : List Col₀) (a : κ) (x : X₀) : ℂ :=
  primaryCarrier H ξ z d x * (((d^2 : ℝ):ℂ) * waveValue (d:ℂ)
    (fun f => observedStress m d H z (primaryNormalized m z d x)
      T.carrier T.connection T.direction f a) vs)

/-- All raw matrix derivatives are purchased on the same compact before the
widths, observer or segment are selected. The slot used by the principal
remainder includes multiplication by I. -/
theorem exists_compact_segment_price (T : PrimaryStressArrays n κ) (J s : ℕ)
    (O K : Set X₀) (op : IsOpen O) (compact : IsCompact K) (inside : K⊆O)
    (regular : T.Regular O) :
    ∃ C : ℝ, 0≤C ∧ ∀ m : ℝ, ∀ z Y : X₀, ∀ d : ℝ, ∀ b : Pos, (b:ℝ)≤1 →
      (∀ t∈Icc (0:ℝ) 1,z+(t*d*(Real.sqrt (2*m))⁻¹) • Y∈K) →
      T.Segment J s m z Y d b C := by
  classical
  let A := (Unit ⊕ Unit ⊕ Fin n) × κ × Fin n
  let read (r : A) (y : X₀) : ℂ :=
    Sum.elim (fun _ => Complex.I*T.carrier y r.2.1 r.2.2)
      (Sum.elim (fun _ => T.connection y r.2.1 r.2.2)
        (fun i => T.direction i y r.2.1 r.2.2)) r.1
  have reg (r : A) : ContDiffOn ℝ ∞ (read r) O := by
    rcases r with ⟨u,a,i⟩
    rcases u with u | u
    · exact contDiffOn_const.mul (regular.1 a i)
    · rcases u with u | l
      · exact regular.2.1 a i
      · exact regular.2.2 l a i
  obtain ⟨C,hC,bound⟩ := exists_compact_coefficient_jet_price (fun _ : A => K)
    (fun _ => compact) read (fun r y hy => (reg r).contDiffAt (op.mem_nhds (inside hy))) 0 (s+1+J)
  refine ⟨C,hC,?_⟩
  intro m z Y d b small track
  have slot (r : A) (k β : ℕ) (hk : k≤s+1+J) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      (b:ℝ)^β*‖iteratedFDeriv ℝ k (read r) (z+(t*d*(Real.sqrt (2*m))⁻¹) • Y)‖≤C := by
    apply (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ b.property.le small)).trans
    simpa only [Nat.add_zero] using bound r k hk _ (track t ht)
  refine ⟨?_,?_,?_⟩
  · intro j hj a i t ht h hh
    exact slot (Sum.inl (),a,i) (j+1+h) (j+h) (by omega) t ht
  · intro j hj l a i t ht h hh
    exact slot (Sum.inr (Sum.inr l),a,i) (j+h) (j+h) (by omega) t ht
  · intro j hj a i t ht h hh
    exact slot (Sum.inr (Sum.inl ()),a,i) (j-1+h) (max 1 j+h) (by omega) t ht

end PrimaryStressArrays

/-- Finite amplitude purchase for the normalized coefficients of this exact
list. It includes all chirp rows. -/
def PrimaryColumnJets (J : ℕ) (m : ℝ) (H : Matrix I₀ I₀ ℂ) (Y : X₀)
    (b : ℝ) (vs : List Col₀) (F : ℝ) : Prop :=
  ∀ p ∈ normalizeHistory (b:ℂ) vs,∀ j,
    SpatialObserverJet J Y (fun y => eval (fun i => (y i:ℂ)) (p j)) F ∧
    ∀ l,SpatialObserverJet J Y (fun y => eval (fun i => (y i:ℂ)) (envelopeRow m H l (p j))) F

/-- Spatial Taylor and carrier prices. The surviving raw position factor
is d². The next d and (d/b)^s are produced by finite cancellation. -/
def physicalPrimaryStressPrice (J s : ℕ) (m : ℝ) (H : Matrix I₀ I₀ ℂ)
    (ξ : StrongDual ℝ X₀) (z x : X₀) (d v b C C₀ F : ℝ) : ℝ :=
  let B := primaryNormalized m z d x
  let l := (Real.sqrt (2*m))⁻¹
  let U := C₀*(max 1 |l|)^J*(observerGrowth m J B)^(s+1)
  let «D» := ((n:ℝ)+2)*((n:ℝ)*((2:ℝ)^J*U*F))
  let M := (max 1 (Real.sqrt (2*m)))^J*((d^2*(d/b)^s)*(d*(s+1)*«D»))
  let R := carrierJetRadius (carrierLinearIncrement H ξ z d v x) (carrierQuadraticIncrement H d v)
  (2:ℝ)^J*(C*R^J*Real.exp (-primaryDamping H (primaryOffset z d x)))*M

/-- This specification only evaluates the three raw arrays. C is available
before the material matrices, angular parameters, widths and cutoffs. -/
def PrimaryArrayPrice (n J : ℕ) (κ : Type*) [Fintype κ] (C : ℝ) : Prop :=
  ∀ (s : ℕ) (m : ℝ) (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ (E n))
    (z x : E n) (v d b : Pos), 0<m → H.transpose=H → (d:ℝ)≤1 → (d:ℝ)≤b → (v:ℝ)≤(d:ℝ)^2 →
    ∀ (O : Set (E n)),IsOpen O → ∀ T : PrimaryStressArrays n κ,T.Regular O →
    ∀ C₀ F : ℝ,0≤C₀ → 0≤F → ∀ vs : List (Fin n → MvPolynomial (Fin n) ℂ),
      vs.length=s+1 → CoefficientsVanish (T.operators m H z) vs →
      let B := primaryNormalized m z d x
      (∀ t∈Icc (0:ℝ) 1,z+(t*(d:ℝ)*(Real.sqrt (2*m))⁻¹) • B∈O) →
      T.Segment J s m z B d b C₀ → PrimaryColumnJets J m H B b vs F →
      ∀ a,ForcingJet J v O {x} (T.modulated m H ξ z d vs a)
        (physicalPrimaryStressPrice J s m H ξ z x d v b C C₀ F)

theorem exists_primary_array_price (n J : ℕ) (κ : Type*) [Fintype κ] :
    ∃ C : ℝ,0<C ∧ PrimaryArrayPrice n J κ C := by
  obtain ⟨C,positive,bought⟩ := exists_modulated_stress_native_price (κ:=κ) (ν:=Fin n) n J
  refine ⟨C,positive,?_⟩
  intro s m H ξ z x v d b hm symm d1 db native O op T regular C₀ F hC hF vs len cancel B track rows amp a
  have vd : (v:ℝ)≤d := native.trans (by nlinarith [mul_nonneg d.property.le (sub_nonneg.mpr d1)])
  let w : {r : ℝ // 0≤r} := ⟨(d:ℝ)^2,sq_nonneg _⟩
  have fee := bought s m H ξ z x v d b w hm symm db vd O op T.carrier T.connection T.direction
    regular.1 regular.2.1 regular.2.2 C₀ F hC hF vs len cancel track rows.1 rows.2.1 rows.2.2 amp a
  let f := T.modulated m H ξ z d vs a
  let price := physicalPrimaryStressPrice J s m H ξ z x d v b C C₀ F
  have measured (k : ℕ) (hk : k≤J) : (v:ℝ)^k*‖iteratedFDeriv ℝ k f x‖≤price := by
    have estimate := fee k hk
    simp only [Fintype.card_fin] at estimate
    exact estimate
  have reg : ContDiffOn ℝ ∞ f O :=
    (primaryCarrier_smooth H ξ z d).contDiffOn.mul
      (observedStress_wave_smoothOn m H z d w hm d.property O T.carrier T.connection T.direction
        regular.1 regular.2.1 regular.2.2 vs a)
  have nonnegative := (mul_nonneg (pow_nonneg v.property.le 0) (norm_nonneg _)).trans (measured 0 (Nat.zero_le _))
  refine ⟨reg,reg.of_le (by simp),nonnegative,?_⟩
  intro k hk y hy
  have e : y=x := mem_singleton_iff.mp hy
  subst y
  exact measured k hk

private theorem primary_normalized_degree (xs : List Col₀) (grade : GradedCoefficients xs)
    (b : ℂ) (f : Col₀) (mem : f ∈ normalizeHistory b xs) :
    RowDegree (3*(xs.length-1)) f := by
  induction xs with
  | nil => simp [normalizeHistory] at mem
  | cons v vs ih =>
    obtain ⟨hd,ht⟩ := grade
    rcases List.mem_cons.mp mem with eq|tail
    · subst f
      intro j
      exact (totalDegree_smul_le _ _).trans (hd j)
    · exact rowDegree_mono (ih ht tail) (by simp only [List.length_cons]; omega)

/-- Make the amplitude input from the selected finite material menu. The
complement R used by every normalized operator is the one in the actual
list vs. The zeroth matrix M remains the same under b-normalization. -/
theorem primaryColumnJets_of_material {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (K : Set Z) (compact : IsCompact K) (J s : ℕ) (m : ℝ) (hm : 0<m)
    (Q : Z → ℕ → (Fin n → MvPolynomial (Fin n) ℂ) → κ → MvPolynomial (Fin n) ℂ)
    (R : Z → Matrix (Fin n) κ ℂ) (L : Z → Matrix (Fin 2) κ ℂ) (B : Z → Fin n → ℂ)
    (U : Z → Matrix (Fin n) (Fin 2) ℂ) (H : Z → Matrix (Fin n) (Fin n) ℂ) (b : Z → ℂ)
    (hQ : ∀ k,0<k → k≤s+1 → ∀ f,SmoothColumnOn K f → SmoothColumnOn K (fun p => Q p k (f p)))
    (hR : ∀ i a,ContDiffOn ℝ ∞ (fun p => R p i a) K) (hL : ∀ a i,ContDiffOn ℝ ∞ (fun p => L p a i) K)
    (hB : ∀ i,ContDiffOn ℝ ∞ (fun p => B p i) K) (hU : ∀ i a,ContDiffOn ℝ ∞ (fun p => U p i a) K)
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun p => H p i j) K) (hb : ContDiffOn ℝ ∞ b K)
    (pos : ∀ p∈K,(twoColumnGram (U p)).PosDef)
    (reserve : ∀ p∈K,∀ i≤3*s+Fintype.card (Fin n),∀ j≤3*s+Fintype.card (Fin n),
      ((i:ℝ)+1)*spectralPlus (gramCross (U p)) (gramDet (U p))+
        ((j:ℝ)+1)*spectralMinus (gramCross (U p)) (gramDet (U p))≠0) :
    ∃ C : ℝ,0≤C ∧ ∀ p∈K,∀ z : X₀,∀ (T : PrimaryStressArrays n κ) (width : ℝ),
      let P := T.operators m (H p) z
      let M := Complex.I • T.carrier z
      let vs := transportCoefficients P M (L p) (B p) m (U p) s (R p)
      b p=(width:ℂ) → (∀ k,0<k → k≤s+1 → Q p k=normalizedOperator (width:ℂ) P k) →
      GradedCoefficients vs → ∀ Y : X₀,PrimaryColumnJets J m (H p) Y width vs (C*(1+‖Y‖)^(3*s+1)) := by
  obtain ⟨C,hC,full⟩ := exists_compact_transport_spatial_jet K compact J s Q R L B m hm U b H
    hQ hR hL hB hU hH hb pos reserve
  refine ⟨C,hC,?_⟩
  intro p hp z T width P M vs same material grade Y f mem j
  have eq := normalizedCoefficients_congr (Q p) (normalizedOperator (width:ℂ) P) (R p) (L p) (B p) m (U p)
    (width:ℂ) s material
  rw [normalizedCoefficients_eq_raw P (fun k a g => stressOperators_scale m (H p) z
    T.carrier T.connection T.direction k a g) (R p) M] at eq
  have degree := primary_normalized_degree vs grade (width:ℂ) f mem
  have len : vs.length=s+1 := transportCoefficients_length P M (L p) (B p) m (U p) s (R p)
  rw [len,Nat.add_sub_cancel] at degree
  apply full p hp f _ degree Y j
  rw [same,eq]
  exact mem

section PhysicalRows

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

/-- Read the symbol, connection and partial direction matrices of the
same ambient map and the same moving rows. -/
def physicalStressArrays (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (G : X₀ → Y₀)
    (rows : X₀ → κ → S) (ξ : StrongDual ℝ X₀) : PrimaryStressArrays n κ :=
  ⟨physicalKernelSymbol j rows ξ,physicalConnectionMatrix j G rows,
    fun l => physicalKernelSymbol j rows (InnerProductSpace.toDual ℝ X₀ (e₀ l))⟩

theorem physicalStressArrays_regular (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (G : X₀ → Y₀)
    (rows : X₀ → κ → S) (ξ : StrongDual ℝ X₀) (O : Set X₀) (op : IsOpen O)
    (g : ContDiffOn ℝ ∞ G O) (imm : ∀ y∈O,Function.Injective (fderiv ℝ G y))
    (rr : ∀ a,ContDiffOn ℝ ∞ (fun y => rows y a) O) :
    (physicalStressArrays j G rows ξ).Regular O := by
  have symbol (u : StrongDual ℝ X₀) (a : κ) (i : Fin n) :
      ContDiffOn ℝ ∞ (fun y => physicalKernelSymbol j rows u y a i) O :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((mixedStressCovector j u (InnerProductSpace.toDual ℝ X₀ (e₀ i))).contDiff.comp_contDiffOn (rr a))
  refine ⟨symbol ξ,?_,fun l => symbol _⟩
  intro a i
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn
    ((homogeneousStress_smooth j G (fun _ => e₀ i) op g imm contDiffOn_const).clm_apply (rr a))

/-- The entire smooth germ is identified at each physical argument. -/
theorem physicalStress_eq_modulated (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (G : X₀ → Y₀)
    (rows : X₀ → κ → S) (m : ℝ) (H : Matrix I₀ I₀ ℂ) (ξ : StrongDual ℝ X₀)
    (z : X₀) (d : ℝ) (hm : 0<m) (hd : 0<d) (symmetric : H.transpose=H)
    (vs : List Col₀) (a : κ) :
    (fun x => complexCovectorStress j G (finitePrimaryCovector m H ξ z d vs) x (rows x a)) =
      (physicalStressArrays j G rows ξ).modulated m H ξ z d vs a := by
  funext y
  have h := finitePrimaryCovector_stress j G rows m d H ξ z (primaryNormalized m z d y) vs hm hd symmetric a
  rw [primaryObserver_normalized m z d hm hd] at h
  rw [h]
  simp only [PrimaryStressArrays.modulated, physicalStressArrays, Complex.ofReal_pow] <;> ring

/-- Three readings of the same covariant tensor. The two real rows refer
to the two real position fields, with no division by a complex phase. -/
structure PhysicalStressRowJets (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (G : X₀ → Y₀)
    (c : X₀ → Fin n → ℂ) (row : X₀ → S) (J : ℕ) (v : Pos) (O : Set X₀) (x : X₀) (C : ℝ) : Prop where
  full : ForcingJet J v O {x} (fun y => complexCovectorStress j G c y (row y)) C
  realPart : ForcingJet J v O {x} (fun y => homogeneousStress j G (primaryRealPart c) y (row y)) C
  imagPart : ForcingJet J v O {x} (fun y => homogeneousStress j G (primaryImagPart c) y (row y)) C

theorem physicalStressRowJets_of_complex (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (G : X₀ → Y₀)
    (c : X₀ → Fin n → ℂ) (row : X₀ → S) (J : ℕ) (v : Pos) (O : Set X₀) (x : X₀)
    (op : IsOpen O) (inside : x∈O) (C : ℝ)
    (paid : ForcingJet J v O {x} (fun y => complexCovectorStress j G c y (row y)) C) :
    PhysicalStressRowJets j G c row J v O x C := by
  have sub := singleton_subset_iff.mpr inside
  have take (L : ℂ →L[ℝ] ℝ) (le : ‖L‖≤1) :=
    (ForcingJet.linear op sub L paid).increase (mul_le_of_le_one_left paid.budget.2.1 le)
  have re : ‖Complex.reCLM‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro q
    simpa only [Complex.reCLM_apply,Real.norm_eq_abs,one_mul] using Complex.abs_re_le_norm q
  have im : ‖Complex.imCLM‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro q
    simpa only [Complex.imCLM_apply,Real.norm_eq_abs,one_mul] using Complex.abs_im_le_norm q
  refine ⟨paid,ForcingJet.congr op sub (take _ re) ?_,ForcingJet.congr op sub (take _ im) ?_⟩
  · intro y _
    exact (complexCovectorStress_re j G c y (row y)).symm
  · intro y _
    exact (complexCovectorStress_im j G c y (row y)).symm

private theorem endpoint_of_segment (m : ℝ) (hm : 0<m) (z x : X₀) (d : Pos) (K : Set X₀)
    (track : ∀ t∈Icc (0:ℝ) 1,z+(t*(d:ℝ)*(Real.sqrt (2*m))⁻¹) • primaryNormalized m z d x∈K) : x∈K := by
  have h := track 1 (by simp)
  rw [one_mul] at h
  change primaryObserver m z d (primaryNormalized m z d x)∈K at h
  rwa [primaryObserver_normalized m z d hm d.property] at h

/-- Early matrix purchase and both physical channel budgets. For every
later segment of this compact window all rows and all native derivatives
are available with the original d² and Taylor factors. -/
theorem compact_physical_primary_stress (J s : ℕ) (C : ℝ) (price : PrimaryArrayPrice n J κ C)
    (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (G : X₀ → Y₀) (rows : X₀ → κ → S)
    (ξ : StrongDual ℝ X₀) (O K : Set X₀) (op : IsOpen O) (ck : IsCompact K) (sub : K⊆O)
    (g : ContDiffOn ℝ ∞ G O) (imm : ∀ y∈O,Function.Injective (fderiv ℝ G y))
    (rr : ∀ a,ContDiffOn ℝ ∞ (fun y => rows y a) O) :
    ∃ C₀ : ℝ,0≤C₀ ∧ ∀ (m : ℝ) (H : Matrix I₀ I₀ ℂ) (z x : X₀) (v d b : Pos),
      0<m → H.transpose=H → (b:ℝ)≤1 → (d:ℝ)≤b → (v:ℝ)≤(d:ℝ)^2 →
      let T := physicalStressArrays j G rows ξ
      let Y := primaryNormalized m z d x
      (∀ t∈Icc (0:ℝ) 1,z+(t*(d:ℝ)*(Real.sqrt (2*m))⁻¹) • Y∈K) →
      ∀ vs : List Col₀,vs.length=s+1 → CoefficientsVanish (T.operators m H z) vs →
      ∀ F : ℝ,0≤F → PrimaryColumnJets J m H Y b vs F → ∀ a,
      PhysicalStressRowJets j G (finitePrimaryCovector m H ξ z d vs) (fun y => rows y a) J v O x
        (physicalPrimaryStressPrice J s m H ξ z x d v b C C₀ F) := by
  let T := physicalStressArrays j G rows ξ
  have reg := physicalStressArrays_regular j G rows ξ O op g imm rr
  obtain ⟨C₀,h₀,early⟩ := T.exists_compact_segment_price J s O K op ck sub reg
  refine ⟨C₀,h₀,?_⟩
  intro m H z x v d b hm symm b1 db native T' Y track vs len cancel F hF amp a
  have inside := sub (endpoint_of_segment m hm z x d K track)
  have paid := price s m H ξ z x v d b hm symm (db.trans b1) db native O op T reg C₀ F h₀ hF
    vs len cancel (fun t ht => sub (track t ht)) (early m z Y d b b1 track) amp a
  apply physicalStressRowJets_of_complex _ _ _ _ _ _ _ _ op inside _
  rw [physicalStress_eq_modulated j G rows m H ξ z d hm d.property symm vs a]
  exact paid

/-- Change the observation variable while retaining the native width v.
Each input slot contributes the true operator norm of the real coframe. -/
theorem coframe_forcing_jet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (W : X₀ ≃L[ℝ] X₀) (J : ℕ) (v : Pos) (O : Set X₀) (x : X₀) (f : X₀ → V) (C : ℝ)
    (fee : ForcingJet J v O {W x} f C) :
    ForcingJet J v (W ⁻¹' O) {x} (f ∘ W) ((max 1 ‖W.toContinuousLinearMap‖)^J*C) := by
  let A := max 1 ‖W.toContinuousLinearMap‖
  have one : 1≤A := le_max_left _ _
  have jet (k : ℕ) :
      ‖iteratedFDeriv ℝ k (f ∘ W) x‖≤‖iteratedFDeriv ℝ k f (W x)‖*‖W.toContinuousLinearMap‖^k := by
    have eq := W.iteratedFDerivWithin_comp_right f (by simp : UniqueDiffOn ℝ (univ : Set X₀))
      (by simp : W x∈(univ : Set X₀)) (i:=k)
    simp only [preimage_univ,iteratedFDerivWithin_univ] at eq
    rw [eq]
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      (iteratedFDeriv ℝ k f (W x)).norm_compContinuousLinearMap_le (fun _ : Fin k => W.toContinuousLinearMap)
  have reg := fee.smooth.comp_continuousLinearMap W.toContinuousLinearMap
  refine ⟨reg,reg.of_le (by simp),mul_nonneg (pow_nonneg (zero_le_one.trans one) _) fee.budget.2.1,?_⟩
  intro k hk y hy
  have eq : y=x := mem_singleton_iff.mp hy
  subst y
  have raised : ‖W.toContinuousLinearMap‖^k≤A^J :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right ..) k).trans (pow_le_pow_right₀ one hk)
  calc
    _ ≤ (v:ℝ)^k*(‖iteratedFDeriv ℝ k f (W x)‖*‖W.toContinuousLinearMap‖^k) :=
      mul_le_mul_of_nonneg_left (jet k) (pow_nonneg v.property.le _)
    _ = ‖W.toContinuousLinearMap‖^k*((v:ℝ)^k*‖iteratedFDeriv ℝ k f (W x)‖) := by ring
    _ ≤ _ := mul_le_mul raised (fee.budget.2.2 k hk (W x) (mem_singleton _))
      (mul_nonneg (pow_nonneg v.property.le _) (norm_nonneg _)) (pow_nonneg (zero_le_one.trans one) _)

/-- Read the unchanged covector components at the real coframe coordinates.
Both zeroth-order arrays are evaluated through its inverse, and each
directional derivative is contracted against its forward matrix. -/
def PrimaryStressArrays.inCoframe (T : PrimaryStressArrays n κ) (W : X₀ ≃L[ℝ] X₀)
    (A : Matrix I₀ I₀ ℝ) : PrimaryStressArrays n κ :=
  ⟨sourceCoordinates W T.carrier,sourceCoordinates W T.connection,directionCoordinates W A T.direction⟩

theorem PrimaryStressArrays.inCoframe_regular (T : PrimaryStressArrays n κ) (W : X₀ ≃L[ℝ] X₀)
    (A : Matrix I₀ I₀ ℝ) (O : Set X₀) (regular : T.Regular O) :
    (T.inCoframe W A).Regular (W.symm ⁻¹' O) := by
  refine ⟨fun a i => (regular.1 a i).comp_continuousLinearMap W.symm.toContinuousLinearMap,
    fun a i => (regular.2.1 a i).comp_continuousLinearMap W.symm.toContinuousLinearMap,?_⟩
  intro l a j
  exact ContDiffOn.sum (s:=Finset.univ) (fun i _ => contDiffOn_const.mul
    ((regular.2.2 i a j).comp_continuousLinearMap W.symm.toContinuousLinearMap))

/-- Entrywise cost in the inverse coframe. This applies to the carrier
and connection slots and to each summand of the directional array before
taking its finite linear combination with the forward root matrix. -/
theorem inverse_coframe_entry_jet (W : X₀ ≃L[ℝ] X₀) (M : X₀ → Matrix κ I₀ ℂ)
    (x : X₀) (k : ℕ) (a : κ) (i : Fin n) :
    ‖iteratedFDeriv ℝ k (fun u => sourceCoordinates W M u a i) (W x)‖≤
      ‖iteratedFDeriv ℝ k (fun y => M y a i) x‖*‖W.symm.toContinuousLinearMap‖^k := by
  let f := fun y => M y a i
  have eq := W.symm.iteratedFDerivWithin_comp_right f (by simp : UniqueDiffOn ℝ (univ : Set X₀))
    (by simp : W.symm (W x)∈(univ : Set X₀)) (i:=k)
  simp only [preimage_univ,iteratedFDerivWithin_univ,W.symm_apply_apply] at eq
  change ‖iteratedFDeriv ℝ k (f ∘ W.symm) (W x)‖≤_
  rw [eq]
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (iteratedFDeriv ℝ k f x).norm_compContinuousLinearMap_le (fun _ : Fin k => W.symm.toContinuousLinearMap)

/-- Compact purchase for an ordinary anisotropic material. The price of the
three arrays is elected after the marked geometry and before selecting d,
b, v or the observation. The observer travels through the physical segment
from z to x. Pullback charges the forward root in every derivative slot. -/
theorem compact_whitened_physical_stress (J s : ℕ) (C : ℝ) (price : PrimaryArrayPrice n J κ C)
    (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (G : X₀ → Y₀) (rows : X₀ → κ → S)
    (H : Matrix I₀ I₀ ℂ) (symm : H.transpose=H) (pos : (phaseImaginaryWeight H).PosDef)
    (ξ : StrongDual ℝ X₀) (O K : Set X₀) (op : IsOpen O) (ck : IsCompact K) (sub : K⊆O)
    (g : ContDiffOn ℝ ∞ G O) (imm : ∀ y∈O,Function.Injective (fderiv ℝ G y))
    (rr : ∀ a,ContDiffOn ℝ ∞ (fun y => rows y a) O) :
    let W := physicalCoframe H symm pos
    let H' := whitenedHessian H
    let ξ' := ξ.comp W.symm.toContinuousLinearMap
    let T := (physicalStressArrays j G rows ξ).inCoframe W (nativeRoot H)
    ∃ C₀ : ℝ,0≤C₀ ∧ ∀ (z x : X₀) (v d b : Pos),
      (b:ℝ)≤1 → (d:ℝ)≤b → (v:ℝ)≤(d:ℝ)^2 →
      (∀ t∈Icc (0:ℝ) 1,z+t • (x-z)∈K) →
      ∀ vs : List Col₀,vs.length=s+1 → CoefficientsVanish (T.operators 1 H' (W z)) vs →
      let Y := primaryNormalized 1 (W z) d (W x)
      ∀ F : ℝ,0≤F → PrimaryColumnJets J 1 H' Y b vs F → ∀ a,
        PhysicalStressRowJets j G (fun y => finitePrimaryCovector 1 H' ξ' (W z) d vs (W y))
          (fun y => rows y a) J v O x ((max 1 ‖W.toContinuousLinearMap‖)^J*
            physicalPrimaryStressPrice J s 1 H' ξ' (W z) (W x) d v b C C₀ F) := by
  intro W H' ξ' T
  have regular := physicalStressArrays_regular j G rows ξ O op g imm rr
  let V := W.symm ⁻¹' O
  let A := W '' K
  have openV : IsOpen V := op.preimage W.symm.continuous
  have compactA : IsCompact A := ck.image W.continuous
  have insideA : A⊆V := by
    rintro _ ⟨u,hu,rfl⟩
    change W.symm (W u)∈O
    rw [W.symm_apply_apply]
    exact sub hu
  have reg : T.Regular V := PrimaryStressArrays.inCoframe_regular _ W (nativeRoot H) O regular
  obtain ⟨C₀,h₀,early⟩ := T.exists_compact_segment_price J s V A openV compactA insideA reg
  refine ⟨C₀,h₀,?_⟩
  intro z x v d b b1 db native segment vs len cancel Y F hF amp a
  have endpt : x∈K := by
    have endpoint := segment 1 (by simp)
    rwa [one_smul,show z+(x-z)=x by abel] at endpoint
  have identity : ((d:ℝ)*(Real.sqrt (2*(1:ℝ)))⁻¹) • Y = W x-W z := by
    have h := primaryObserver_normalized 1 (W z) d zero_lt_one d.property (W x)
    change W z+((d:ℝ)*(Real.sqrt (2*(1:ℝ)))⁻¹) • Y=W x at h
    exact eq_sub_of_add_eq' h
  have track (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      W z+(t*(d:ℝ)*(Real.sqrt (2*(1:ℝ)))⁻¹) • Y∈A := by
    refine ⟨z+t • (x-z),segment t ht,?_⟩
    rw [map_add,map_smul,map_sub,← identity,smul_smul,mul_assoc]
  have fee := price s 1 H' ξ' (W z) (W x) v d b zero_lt_one (whitenedHessian_symm H symm) (db.trans b1) db native
    V openV T reg C₀ F h₀ hF vs len cancel (fun t ht => insideA (track t ht)) (early 1 (W z) Y d b b1 track) amp a
  have pull := coframe_forcing_jet W J v V x _ _ fee
  have window : W ⁻¹' V=O := by ext y; simp [V]
  rw [window] at pull
  apply physicalStressRowJets_of_complex _ _ _ _ _ _ _ _ op (sub endpt) _
  apply ForcingJet.congr op (singleton_subset_iff.mpr (sub endpt)) pull
  intro y _
  have actual := finite_whitened_original_trace j G rows H symm pos ξ z y d d.property vs a
  change _=((d:ℝ):ℂ)^2*primaryCarrier H ξ z d y*
    waveValue ((d:ℝ):ℂ) (fun f => observedStress 1 d H' (W z) (primaryNormalized 1 (W z) d (W y))
      T.carrier T.connection T.direction f a) vs at actual
  refine actual.trans ?_
  let wave := waveValue ((d:ℝ):ℂ) (fun f => observedStress 1 d H' (W z) (primaryNormalized 1 (W z) d (W y))
    T.carrier T.connection T.direction f a) vs
  change ((d:ℝ):ℂ)^2 * primaryCarrier H ξ z d y * wave =
    primaryCarrier H' ξ' (W z) d (W y) * ((((d:ℝ)^2:ℝ):ℂ) * wave)
  have ph : primaryCarrier H' ξ' (W z) d (W y) = primaryCarrier H ξ z d y :=
    primaryCarrier_whitened H symm pos ξ z y d
  rw [ph, Complex.ofReal_pow]
  ring

end PhysicalRows

section RieszMetric

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
variable {k : ℕ}

/-- Projected ambient coordinates using the Riesz right inverse of the
same shape row used by metric reconstruction. -/
def rieszTestRows (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (μ : ℝ) (G : X₀ → Y₀)
    (frame : X₀ → E k →L[ℝ] Y₀) (strength : X₀ → E k →L[ℝ] E k)
    (basis : Module.Basis κ ℝ S) (y : X₀) (a : κ) : S :=
  let B := physicalMaterialShapeRow j μ G frame strength y
  basis a-metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv B (B (basis a))

theorem rieszTestRows_sum (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (μ : ℝ) (G : X₀ → Y₀)
    (frame : X₀ → E k →L[ℝ] Y₀) (strength : X₀ → E k →L[ℝ] E k)
    (basis : Module.Basis κ ℝ S) (y : X₀) (t : S) :
    let B := physicalMaterialShapeRow j μ G frame strength y
    let R := metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv B
    t-R (B t)=∑ a,basis.repr t a • rieszTestRows j μ G frame strength basis y a := by
  intro B R
  let P : S →L[ℝ] S := ContinuousLinearMap.id ℝ S-R.comp B
  have identity := congrArg (fun q => P q) (basis.sum_repr t)
  simp only [map_sum, map_smul] at identity
  exact identity.symm

theorem rieszTestRows_regular (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (μ α : ℝ) (G : X₀ → Y₀)
    (frame : X₀ → E k →L[ℝ] Y₀) (strength : X₀ → E k →L[ℝ] E k)
    (basis : Module.Basis κ ℝ S) (O : Set X₀) (op : IsOpen O)
    (source : PhysicalShapeRowSource μ α G frame strength O)
    (hf : ContDiffOn ℝ ∞ frame O) (hs : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ y∈O,∀ q : E k,frame y (strength y q)∈(LinearMap.range (fderiv ℝ G y).toLinearMap)ᗮ) :
    ∀ a,ContDiffOn ℝ ∞ (fun y => rieszTestRows j μ G frame strength basis y a) O := by
  let B := physicalMaterialShapeRow j μ G frame strength
  let R := fun y => metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (B y)
  have g : ContDiffOn ℝ ∞ G O := fun y hy => (source.regular y hy).contDiffWithinAt
  have reg : ContDiffOn ℝ ∞ B O := by
    apply physicalMaterialShapeRow_smooth j μ G frame strength
    intro i
    apply contDiffOn_infty.mpr
    intro d
    exact CriticalEmbedding.NewBatch09.contDiffOn_normalizedNormalShapeRow μ G _ op d
      (g.of_le (by simp)) ((hf.clm_apply (hs.clm_apply contDiffOn_const)).of_le (by simp))
      (fun y hy => normal y hy _)
  have inv : ContDiffOn ℝ ∞ R O := (contMDiffOn_metricRowRightInverse
    (fun _ => (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv) B contMDiffOn_const
    reg.contMDiffOn (fun _ _ u hu => real_inner_self_pos.mpr hu) (source.material_onto j)).contDiffOn
  intro a
  exact contDiffOn_const.sub (inv.clm_apply (reg.clm_apply contDiffOn_const))

/-- A genuine variation of the induced metric in fixed physical tangent
slots. Spatial derivatives below differentiate this function of y. -/
def primaryMetricVariation (G V : X₀ → Y₀) (u w y : X₀) : ℝ :=
  deriv (fun t : ℝ => inducedMetric (I:=𝓘(ℝ,X₀)) (fun p => G p+t • V p) y
    ((tangentSpaceCastModel 𝓘(ℝ,X₀) y).symm u)
    ((tangentSpaceCastModel 𝓘(ℝ,X₀) y).symm w)) 0

/-- A pair of reconstructed metric readings from a physical kernel row
expansion. Rows and their coefficients may both vary over the open window.
All coordinate derivatives and the factor 2μ are included in the price. -/
theorem metricVariation_of_stress_coordinates
    (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (μ : ℝ) (G : X₀ → Y₀)
    (frame : X₀ → E k →L[ℝ] Y₀) (strength : X₀ → E k →L[ℝ] E k)
    (c : X₀ → Fin n → ℂ) (rows : X₀ → κ → S) («λ₀» : κ → X₀ → ℝ)
    (u w x : X₀) (J : ℕ) (v : Pos) (O : Set X₀) (op : IsOpen O) (hx : x∈O)
    (C P : κ → ℝ) (cp : ∀ a,ForcingJet J v O {x} («λ₀» a) (P a))
    (stress : ∀ a,PhysicalStressRowJets j G c (fun y => rows y a) J v O x (C a))
    (expands : ∀ y∈O,let B := physicalMaterialShapeRow j μ G frame strength y
      let R := metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv B
      let t := j.symm (symmetricSquareProduct X₀ u w)
      t-R (B t)=∑ a,«λ₀» a y • rows y a)
    (reading : ∀ y∈O,let B := physicalMaterialShapeRow j μ G frame strength y
      let R := metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv B
      let t := j.symm (symmetricSquareProduct X₀ u w)
      let q := t-R (B t)
      primaryMetricVariation G (reconstructedPosition j μ G (primaryRealPart c) frame strength) u w y =
        2*μ*(complexCovectorStress j G c y q).re ∧
      primaryMetricVariation G (reconstructedPosition j μ G (primaryImagPart c) frame strength) u w y =
        2*μ*(complexCovectorStress j G c y q).im) :
    let fee := |2*μ| * ∑ a,(2:ℝ)^J*P a*C a
    ForcingJet J v O {x} (primaryMetricVariation G
      (reconstructedPosition j μ G (primaryRealPart c) frame strength) u w) fee ∧
    ForcingJet J v O {x} (primaryMetricVariation G
      (reconstructedPosition j μ G (primaryImagPart c) frame strength) u w) fee := by
  intro fee
  have sub := singleton_subset_iff.mpr hx
  have one (V : X₀ → X₀) (paid : ∀ a,ForcingJet J v O {x}
      (fun y => homogeneousStress j G V y (rows y a)) (C a))
      (eq : ∀ y∈O,primaryMetricVariation G (reconstructedPosition j μ G V frame strength) u w y=
        2*μ*(homogeneousStress j G V y (∑ a,«λ₀» a y • rows y a))) :
      ForcingJet J v O {x} (primaryMetricVariation G (reconstructedPosition j μ G V frame strength) u w) fee := by
    have sum := ForcingJet.sum op sub Finset.univ _ _ (fun a _ => ForcingJet.product op sub (cp a) (paid a))
    apply ForcingJet.congr op sub (ForcingJet.scale op sub (2*μ) sum)
    intro y hy
    rw [eq y hy,map_sum]
    simp only [map_smul,Pi.smul_apply,smul_eq_mul]
  constructor
  · apply one (primaryRealPart c) (fun a => (stress a).realPart)
    intro y hy
    simpa only [complexCovectorStress_re,expands y hy] using (reading y hy).1
  · apply one (primaryImagPart c) (fun a => (stress a).imagPart)
    intro y hy
    simpa only [complexCovectorStress_im,expands y hy] using (reading y hy).2

private theorem constant_real_forcing (a : ℝ) (J : ℕ) (v : Pos) (O : Set X₀) (x : X₀) :
    ForcingJet J v O {x} (fun _ => a) |a| := by
  refine ⟨contDiffOn_const,contDiffOn_const,abs_nonneg _,?_⟩
  intro k _ y _
  cases k with
  | zero => simp only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs,le_rfl]
  | succ k =>
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _) _,Pi.zero_apply,norm_zero,mul_zero]
    exact abs_nonneg _

/-- Reconstruct the two actual first variations from the finite physical
covector. Coordinates in the fixed ambient basis are applied to the
projected basis rows. The projected rows vary with the whole Riesz
inverse, so its derivatives remain in their three-array price. -/
theorem finite_primary_metric_native_jet (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (μ α : ℝ) (nonzero : μ≠0) (G : X₀ → Y₀) (frame : X₀ → E k →L[ℝ] Y₀)
    (strength : X₀ → E k →L[ℝ] E k) (basis : Module.Basis κ ℝ S)
    (m d : ℝ) (H : Matrix I₀ I₀ ℂ) (ξ : StrongDual ℝ X₀) (z : X₀) (vs : List Col₀)
    (O : Set X₀) (op : IsOpen O) (source : PhysicalShapeRowSource μ α G frame strength O)
    (imm : ∀ y∈O,Function.Injective (fderiv ℝ G y)) (hf : ContDiffOn ℝ ∞ frame O)
    (hs : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ y∈O,∀ q : E k,frame y (strength y q)∈(LinearMap.range (fderiv ℝ G y).toLinearMap)ᗮ)
    (x : X₀) (hx : x∈O) (J : ℕ) (v : Pos) (C : κ → ℝ) :
    let c := finitePrimaryCovector m H ξ z d vs
    let rows := rieszTestRows j μ G frame strength basis
    (∀ a,PhysicalStressRowJets j G c (fun y => rows y a) J v O x (C a)) → ∀ u w : X₀,
    let t := j.symm (symmetricSquareProduct X₀ u w)
    let fee := |2*μ| * ∑ a,(2:ℝ)^J*|basis.repr t a| * C a
    ForcingJet J v O {x} (primaryMetricVariation G
      (reconstructedPosition j μ G (primaryRealPart c) frame strength) u w) fee ∧
    ForcingJet J v O {x} (primaryMetricVariation G
      (reconstructedPosition j μ G (primaryImagPart c) frame strength) u w) fee := by
  intro c rows stress u w t fee
  have vary := (finitePrimaryCovector_metric_derivatives j μ α nonzero G frame strength m d H ξ z vs
    op source imm hf hs normal).2.2
  apply metricVariation_of_stress_coordinates j μ G frame strength c rows (fun a _ => basis.repr t a)
    u w x J v O op hx C _ (fun a => constant_real_forcing _ J v O x) stress
  · intro y _
    exact rieszTestRows_sum j μ G frame strength basis y t
  · intro y hy
    exact ⟨(vary y hy u w).2.1.deriv,(vary y hy u w).2.2.deriv⟩

/-- Apply the original Riesz reconstruction to a physically pulled
coframe wave. These are the original coordinate covector components as
functions of the original physical point. -/
theorem whitened_primary_metric_native_jet (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (μ α : ℝ) (nonzero : μ≠0) (G : X₀ → Y₀) (frame : X₀ → E k →L[ℝ] Y₀)
    (strength : X₀ → E k →L[ℝ] E k) (basis : Module.Basis κ ℝ S)
    (H : Matrix I₀ I₀ ℂ) (symm : H.transpose=H) (pos : (phaseImaginaryWeight H).PosDef)
    (ξ : StrongDual ℝ X₀) (z : X₀) (d : ℝ) (vs : List Col₀)
    (O : Set X₀) (op : IsOpen O) (source : PhysicalShapeRowSource μ α G frame strength O)
    (imm : ∀ y∈O,Function.Injective (fderiv ℝ G y)) (hf : ContDiffOn ℝ ∞ frame O)
    (hs : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ y∈O,∀ q : E k,frame y (strength y q)∈(LinearMap.range (fderiv ℝ G y).toLinearMap)ᗮ)
    (x : X₀) (hx : x∈O) (J : ℕ) (v : Pos) (C : κ → ℝ) :
    let W := physicalCoframe H symm pos
    let c := fun y => finitePrimaryCovector 1 (whitenedHessian H) (ξ.comp W.symm.toContinuousLinearMap) (W z) d vs (W y)
    let rows := rieszTestRows j μ G frame strength basis
    (∀ a,PhysicalStressRowJets j G c (fun y => rows y a) J v O x (C a)) → ∀ u w : X₀,
    let t := j.symm (symmetricSquareProduct X₀ u w)
    let fee := |2*μ| * ∑ a,(2:ℝ)^J*|basis.repr t a| * C a
    ForcingJet J v O {x} (primaryMetricVariation G
      (reconstructedPosition j μ G (primaryRealPart c) frame strength) u w) fee ∧
    ForcingJet J v O {x} (primaryMetricVariation G
      (reconstructedPosition j μ G (primaryImagPart c) frame strength) u w) fee := by
  intro W c rows stress u w t fee
  have smooth (i : Fin n) : ContDiff ℝ ∞ (fun y => c y i) :=
    (finitePrimaryCovector_smooth_component 1 (whitenedHessian H) (ξ.comp W.symm.toContinuousLinearMap)
      (W z) d vs i).comp W.toContinuousLinearMap.contDiff
  have realPart := (original_primary_metric_projection j μ α nonzero G (primaryRealPart c) frame strength op
    source imm (primaryRealPart_smooth c smooth).contDiffOn hf hs normal).2
  have imagPart := (original_primary_metric_projection j μ α nonzero G (primaryImagPart c) frame strength op
    source imm (primaryImagPart_smooth c smooth).contDiffOn hf hs normal).2
  apply metricVariation_of_stress_coordinates j μ G frame strength c rows (fun a _ => basis.repr t a)
    u w x J v O op hx C _ (fun a => constant_real_forcing _ J v O x) stress
  · intro y _
    exact rieszTestRows_sum j μ G frame strength basis y t
  · intro y hy
    simpa only [primaryMetricVariation,complexCovectorStress_re,complexCovectorStress_im] using
      And.intro (realPart y hy u w).2.deriv (imagPart y hy u w).2.deriv

end RieszMetric

section MovingBasis

variable {k : ℕ} {S M : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,(E n)) ∞ M]
variable {F : M → (E (criticalDim n))} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
variable («D» : NormalMeanChart S k F e σ)

private def materialProj (y : X₀) : S →L[ℝ] S :=
  ContinuousLinearMap.id ℝ S-(metricRowRightInverse («D».metric y) («D».row y)).comp («D».row y)

private def rieszProj (y : X₀) : S →L[ℝ] S :=
  ContinuousLinearMap.id ℝ S-
    (metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv («D».row y)).comp («D».row y)

private theorem materialProj_fix (y : X₀) (q : S) (hq : q∈(«D».row y).ker) : materialProj «D» y q=q := by
  change q-metricRowRightInverse («D».metric y) («D».row y) («D».row y q)=q
  rw [show «D».row y q=0 from hq,map_zero,sub_zero]

private theorem rieszProj_mem {y : X₀} (hy : y∈«D».domain) (t : S) : rieszProj «D» y t∈(«D».row y).ker := by
  let R := metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv («D».row y)
  change «D».row y (t-R («D».row y t))=0
  rw [map_sub,metricRowRightInverse_rightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
    (fun t ht => real_inner_self_pos.mpr ht) _ («D».onto y hy),sub_self]

/-- A single local dual frame reads every Riesz-projected test tensor in the
continued rows of the *central kernel basis* used by ordinary transport.
The material projector may be oblique. Inverting the map between its two
complementary summands supplies the genuine varying coordinate functions. -/
theorem exists_material_kernel_coordinates (z : X₀) (hz : z∈«D».domain) (basis : Module.Basis κ ℝ («D».row z).ker) :
    ∃ (O : Set X₀) (dual : κ → X₀ → StrongDual ℝ S),IsOpen O ∧ z∈O ∧ O⊆«D».domain ∧
      (∀ a,ContDiffOn ℝ ∞ (dual a) O) ∧
      ∀ y∈O,∀ t : S,
        t-metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv («D».row y) («D».row y t)=
        ∑ a,dual a y t • materialKernelRows «D» z basis y a := by
  classical
  let P := materialProj «D»
  let Q := rieszProj «D»
  let one : S →L[ℝ] S := ContinuousLinearMap.id ℝ S
  let A (y : X₀) := (P y).comp (P z)+(one-P y).comp (one-P z)
  have regP : ContDiffOn ℝ ∞ P «D».domain := by
    have inv := (contMDiffOn_metricRowRightInverse «D».metric «D».row «D».metricSmooth.contMDiffOn «D».rowSmooth.contMDiffOn
      «D».positive «D».onto).contDiffOn
    exact contDiffOn_const.sub (inv.clm_comp «D».rowSmooth)
  have regQ : ContDiffOn ℝ ∞ Q «D».domain := by
    have inv := (contMDiffOn_metricRowRightInverse
      (fun _ : X₀ => (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv) «D».row contMDiffOn_const
      «D».rowSmooth.contMDiffOn (fun _ _ q hq => real_inner_self_pos.mpr hq) «D».onto).contDiffOn
    exact contDiffOn_const.sub (inv.clm_comp «D».rowSmooth)
  have regular : ContDiffOn ℝ ∞ A «D».domain :=
    (regP.clm_comp contDiffOn_const).add ((contDiffOn_const.sub regP).clm_comp contDiffOn_const)
  have idem (y : X₀) (hy : y∈«D».domain) (q : S) : P y (P y q)=P y q :=
    materialProj_fix «D» y _ («D».kernelPart_mem hy q)
  have atSite : A z=one := by
    ext q
    change P z (P z q)+((q-P z q)-P z (q-P z q))=q
    rw [map_sub,idem z hz q]
    abel
  let O := «D».domain ∩ A ⁻¹' {u : S →L[ℝ] S | u.IsInvertible}
  have openO : IsOpen O := regular.continuousOn.isOpen_inter_preimage «D».openDomain
    ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have here : z∈O := by
    refine ⟨hz,?_⟩
    change (A z).IsInvertible
    rw [atSite]
    exact ⟨ContinuousLinearEquiv.refl ℝ S,rfl⟩
  have subset : O⊆«D».domain := inter_subset_left
  let atKer := (P z).codRestrict («D».row z).ker (fun q => «D».kernelPart_mem hz q)
  let dual (a : κ) (y : X₀) : StrongDual ℝ S :=
    ((basis.coord a).toContinuousLinearMap.comp atKer).comp ((A y).inverse.comp (Q y))
  have inverse : ContDiffOn ℝ ∞ (fun y => (A y).inverse) O := by
    intro y hy
    have inv : (A y).IsInvertible := hy.2
    exact (inv.contDiffAt_map_inverse.comp y (regular.contDiffAt («D».openDomain.mem_nhds hy.1))).contDiffWithinAt
  refine ⟨O,dual,openO,here,subset,fun a => contDiffOn_const.clm_comp (inverse.clm_comp (regQ.mono subset)),?_⟩
  intro y hy t
  let h := (A y).inverse (Q y t)
  have inv : (A y).IsInvertible := hy.2
  have split : P y (A y h)=P y (P z h) := by
    change P y (P y (P z h)+((h-P z h)-P y (h-P z h)))=P y (P z h)
    rw [map_add,map_sub,idem y hy.1 (P z h),idem y hy.1 (h-P z h),sub_self,add_zero]
  have repr := congrArg ((P y).comp («D».row z).ker.subtypeL) (basis.sum_repr (atKer h))
  have expands : P y (P z h)=∑ a,dual a y t • materialKernelRows «D» z basis y a := by
    simp only [map_sum,map_smul,ContinuousLinearMap.comp_apply,Submodule.subtypeL_apply] at repr
    exact repr.symm
  change Q y t=_
  calc
    Q y t=P y (Q y t) := (materialProj_fix «D» y _ (rieszProj_mem «D» hy.1 t)).symm
    _ = P y (A y h) := congrArg (P y) (inv.self_apply_inverse (Q y t)).symm
    _ = _ := split.trans expands

/-- Select the true coordinate derivative fee over the whole observation
compact. A fixed tensor is inserted *after* this purchase, so the bound
for its native jets is linear in its norm. -/
theorem compact_material_coordinate_jet (J : ℕ) (O K : Set X₀) (op : IsOpen O) (ck : IsCompact K) (sub : K⊆O)
    (dual : κ → X₀ → StrongDual ℝ S) (smooth : ∀ a,ContDiffOn ℝ ∞ (dual a) O) :
    ∃ P : ℝ,0≤P ∧ ∀ a,∀ x∈K,∀ v : Pos,(v:ℝ)≤1 → ∀ t : S,
      ForcingJet J v O {x} (fun y => dual a y t) (‖t‖*P) := by
  obtain ⟨P,nonneg,budget⟩ := exists_compact_coefficient_jet_price (fun _ : κ => K) (fun _ => ck)
    dual (fun a y hy => (smooth a).contDiffAt (op.mem_nhds (sub hy))) 0 J
  refine ⟨P,nonneg,?_⟩
  intro a x hx v small t
  have fee : ForcingJet J v O {x} (dual a) P := by
    refine ⟨smooth a,(smooth a).of_le (by simp),nonneg,?_⟩
    intro i hi y hy
    have e : y=x := mem_singleton_iff.mp hy
    subst y
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ v.property.le small)).trans
      (by simpa only [Nat.add_zero] using budget a i hi x hx)
  let ev := ContinuousLinearMap.apply ℝ ℝ t
  have h : ‖ev‖≤‖t‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro q
    exact (q.le_opNorm t).trans_eq (mul_comm _ _)
  exact (ForcingJet.linear op (singleton_subset_iff.mpr (sub hx)) ev fee).increase
    (mul_le_mul_of_nonneg_right h nonneg)

/-- The shape of the normal chart already contains its strength. Reading
that frame with the identity strength recovers the literal terminal row. -/
theorem normalChart_physical_shape (y : X₀) (hy : y∈«D».domain)
    (regular : ContDiffAt ℝ ∞ (F ∘ (e.symm : X₀ → M)) y) :
    «D».row y=physicalMaterialShapeRow «D».stress σ (F ∘ (e.symm : X₀ → M)) «D».frame
      (fun _ => ContinuousLinearMap.id ℝ (E k)) y := by
  apply PhysicalRowReading.eq_material _ regular
  intro a b
  simp only [ContinuousLinearMap.comp_id] <;> exact «D».shape y hy a b

/-- Feed ordinary transport's exact central kernel frame to the original
metric reconstruction. The neighborhood and the coordinate prices precede
the covector, tensor pair, observation and native width. The same theorem
therefore applies to finite waves in physical and whitened coordinates. -/
theorem ordinary_kernel_metric_native_price (z : X₀) (hz : z∈«D».domain) (basis : Module.Basis κ ℝ («D».row z).ker)
    (α : ℝ) (nonzero : σ≠0) (J : ℕ)
    (source : PhysicalShapeRowSource σ α (F ∘ (e.symm : X₀ → M)) «D».frame
      (fun _ => ContinuousLinearMap.id ℝ (E k)) «D».domain)
    (imm : ∀ y∈«D».domain,Function.Injective (fderiv ℝ (F ∘ (e.symm : X₀ → M)) y)) :
    let G := F ∘ (e.symm : X₀ → M)
    let str := fun _ : X₀ => ContinuousLinearMap.id ℝ (E k)
    let rows := materialKernelRows «D» z basis
    ∃ O : Set X₀,IsOpen O ∧ z∈O ∧ O⊆«D».domain ∧ ∀ K⊆O,IsCompact K →
    ∃ P : ℝ,0≤P ∧ ∀ c : X₀ → Fin n → ℂ,(∀ i,ContDiff ℝ ∞ (fun y => c y i)) →
      ∀ x∈K,∀ v : Pos,(v:ℝ)≤1 → ∀ C : κ → ℝ,
      (∀ a,PhysicalStressRowJets «D».stress G c (fun y => rows y a) J v O x (C a)) →
      ∀ u w : X₀,
        let t := «D».stress.symm (symmetricSquareProduct X₀ u w)
        let fee := |2*σ| * ∑ a,(2:ℝ)^J*(‖t‖*P)*C a
        ForcingJet J v O {x} (primaryMetricVariation G
          (reconstructedPosition «D».stress σ G (primaryRealPart c) «D».frame str) u w) fee ∧
        ForcingJet J v O {x} (primaryMetricVariation G
          (reconstructedPosition «D».stress σ G (primaryImagPart c) «D».frame str) u w) fee := by
  intro G str rows
  obtain ⟨O,dual,op,here,inD,reg,expands⟩ := exists_material_kernel_coordinates «D» z hz basis
  refine ⟨O,op,here,inD,?_⟩
  intro K sub ck
  obtain ⟨P,nonneg,priced⟩ := compact_material_coordinate_jet J O K op ck sub dual reg
  refine ⟨P,nonneg,?_⟩
  intro c sm x hx v small C stress u w t fee
  have normal (y : X₀) (hy : y∈«D».domain) (q : E k) := «D».normal y hy q
  have realPart := (original_primary_metric_projection «D».stress σ α nonzero G (primaryRealPart c) «D».frame str
    «D».openDomain source imm (primaryRealPart_smooth c sm).contDiffOn «D».frameSmooth contDiffOn_const normal).2
  have imagPart := (original_primary_metric_projection «D».stress σ α nonzero G (primaryImagPart c) «D».frame str
    «D».openDomain source imm (primaryImagPart_smooth c sm).contDiffOn «D».frameSmooth contDiffOn_const normal).2
  apply metricVariation_of_stress_coordinates «D».stress σ G «D».frame str c rows (fun a y => dual a y t)
    u w x J v O op (sub hx) C (fun _ => ‖t‖*P) (fun a => priced a x hx v small t) stress
  · intro y hy
    have row := normalChart_physical_shape «D» y (inD hy) (source.regular y (inD hy))
    simpa only [row] using expands y hy t
  · intro y hy
    simpa only [primaryMetricVariation,complexCovectorStress_re,complexCovectorStress_im] using
      And.intro (realPart y (inD hy) u w).2.deriv (imagPart y (inD hy) u w).2.deriv

/-- Final single-site price. First select the common kernel-coordinate
window, then purchase the two compact tables. Every later wave with the
actual finite cancellations has three covariant row budgets and both
original metric variation budgets on that same window. In particular
the late list may be the one constructed with a fixed material pivot. -/
theorem material_whitened_stress_metric_price (J s : ℕ) (C : ℝ) (price : PrimaryArrayPrice n J κ C)
    (z : X₀) (hz : z∈«D».domain) (basis : Module.Basis κ ℝ («D».row z).ker)
    (H : Matrix I₀ I₀ ℂ) (symm : H.transpose=H) (pos : (phaseImaginaryWeight H).PosDef)
    (ξ : StrongDual ℝ X₀) (α : ℝ) (nonzero : σ≠0)
    (source : PhysicalShapeRowSource σ α (F ∘ (e.symm : X₀ → M)) «D».frame
      (fun _ => ContinuousLinearMap.id ℝ (E k)) «D».domain)
    (imm : ∀ y∈«D».domain,Function.Injective (fderiv ℝ (F ∘ (e.symm : X₀ → M)) y)) :
    let G := F ∘ (e.symm : X₀ → M)
    let str := fun _ : X₀ => ContinuousLinearMap.id ℝ (E k)
    let rows := materialKernelRows «D» z basis
    let W := physicalCoframe H symm pos
    let H' := whitenedHessian H
    let ξ' := ξ.comp W.symm.toContinuousLinearMap
    let T := (physicalStressArrays «D».stress G rows ξ).inCoframe W (nativeRoot H)
    ∃ O : Set X₀,IsOpen O ∧ z∈O ∧ O⊆«D».domain ∧ ∀ K⊆O,IsCompact K →
    ∃ C₀ P : ℝ,0≤C₀ ∧ 0≤P ∧ ∀ (x : X₀) (v d b : Pos),(b:ℝ)≤1 → (d:ℝ)≤b → (v:ℝ)≤(d:ℝ)^2 →
      (∀ t∈Icc (0:ℝ) 1,z+t • (x-z)∈K) →
      ∀ vs : List Col₀,vs.length=s+1 → CoefficientsVanish (T.operators 1 H' (W z)) vs →
      ∀ F₀ : ℝ,0≤F₀ → PrimaryColumnJets J 1 H' (primaryNormalized 1 (W z) d (W x)) b vs F₀ →
      let c := fun y => finitePrimaryCovector 1 H' ξ' (W z) d vs (W y)
      let cost := (max 1 ‖W.toContinuousLinearMap‖)^J*physicalPrimaryStressPrice J s 1 H' ξ' (W z) (W x) d v b C C₀ F₀
      (∀ a,PhysicalStressRowJets «D».stress G c (fun y => rows y a) J v O x cost) ∧
      ∀ u w : X₀,let t := «D».stress.symm (symmetricSquareProduct X₀ u w)
        let fee := |2*σ| * ∑ _a : κ,(2:ℝ)^J*(‖t‖*P)*cost
        ForcingJet J v O {x} (primaryMetricVariation G
          (reconstructedPosition «D».stress σ G (primaryRealPart c) «D».frame str) u w) fee ∧
        ForcingJet J v O {x} (primaryMetricVariation G
          (reconstructedPosition «D».stress σ G (primaryImagPart c) «D».frame str) u w) fee := by
  classical
  intro G str rows W H' ξ' T
  obtain ⟨O,op,here,inD,buy⟩ := ordinary_kernel_metric_native_price «D» z hz basis α nonzero J source imm
  refine ⟨O,op,here,inD,?_⟩
  intro K sub ck
  obtain ⟨P,hP,reconstruct⟩ := buy K sub ck
  have regular : ContDiffOn ℝ ∞ G O := fun y hy => (source.regular y (inD hy)).contDiffWithinAt
  have rr := (materialKernelRows_spec «D» z hz basis).2.1
  obtain ⟨C₀,h₀,physical⟩ := compact_whitened_physical_stress J s C price «D».stress G rows H symm pos ξ
    O K op ck sub regular (fun y hy => imm y (inD hy)) (fun a => (rr a).mono inD)
  refine ⟨C₀,P,h₀,hP,?_⟩
  intro x v d b small db native segment vs len cancel F₀ hF amp c cost
  have stress := physical z x v d b small db native segment vs len cancel F₀ hF amp
  have xK : x∈K := by
    have endpoint := segment 1 (by simp)
    rwa [one_smul,show z+(x-z)=x by abel] at endpoint
  have d1 := db.trans small
  have v1 : (v:ℝ)≤1 := native.trans (pow_le_one₀ d.property.le d1)
  have smooth (i : Fin n) : ContDiff ℝ ∞ (fun y => c y i) :=
    (finitePrimaryCovector_smooth_component 1 H' ξ' (W z) d vs i).comp W.toContinuousLinearMap.contDiff
  exact ⟨stress,reconstruct c smooth x xK v v1 (fun _ => cost) stress⟩

end MovingBasis
end CriticalEmbedding.Endpoint.PrimaryGaussianTransport
end
