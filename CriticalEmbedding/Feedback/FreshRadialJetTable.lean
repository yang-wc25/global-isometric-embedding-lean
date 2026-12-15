import CriticalEmbedding.Feedback.FreshRadialTransport

noncomputable section
open Set Filter Metric Function Matrix CriticalEmbedding.Phase1
open scoped Classical ContDiff Topology Matrix ComplexOrder MatrixOrder
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.FreshTable
open CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open MvPolynomial CriticalEmbedding.NewBatch06 CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open GlobalEmbedding.Offline GlobalEmbedding.Paper
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 1800
set_option synthInstance.maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
local notation "V" => CriticalEmbedding.E n
local notation "Idx" => Fin n
local notation "Poly" => MvPolynomial (Fin n) ℂ
local notation "en" => EuclideanSpace.basisFun (Fin n) ℝ

/-- The single border j=s is never requested: incidence j contributes
to transport order j+2, and a depth-s solution sees only up to s+1.
q=0 for connection, q=1 for direction, q=2 for principal symbol. -/
abbrev Samples (n : ℕ) (κ : Type*) (s q : ℕ) :=
  (j : Fin s) → κ → Fin n → (Fin (j.val+q) → Fin n) → ℂ

def buy (s q : ℕ) (f : V → Matrix κ Idx ℂ) (z : V) (b : ℝ) : Samples n κ s q :=
  fun j a i w => (b:ℂ)^(j.val+1) *
    iteratedFDeriv ℝ (j.val+q) (fun y => f y a i) z (fun l => en (w l))

theorem buy_norm {s q J : ℕ} (f : V → Matrix κ Idx ℂ) (z Y : V) (d b C₀ : ℝ)
    (bp : 0 ≤ b) (cp : 0 ≤ C₀)
    (rows : ∀ j : Fin s, SegmentRawRows 1 f z Y d b J (j.val+q) (j.val+1) C₀) :
    ‖buy s q f z b‖ ≤ C₀ := by
  refine (pi_norm_le_iff_of_nonneg cp).mpr (fun j =>
    (pi_norm_le_iff_of_nonneg cp).mpr (fun a =>
      (pi_norm_le_iff_of_nonneg cp).mpr (fun i =>
        (pi_norm_le_iff_of_nonneg cp).mpr (fun w => ?_))))
  let A := iteratedFDeriv ℝ (j.val+q) (fun y => f y a i) z
  have entry : ‖A (fun l => en (w l))‖ ≤ ‖A‖ := by
    apply (A.le_opNorm _).trans
    simp
  have jet := rows j a i 0 (by norm_num) 0 (Nat.zero_le _)
  simp only [Nat.add_zero,zero_mul,zero_smul,add_zero] at jet
  unfold buy
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg bp]
  exact (mul_le_mul_of_nonneg_left entry (pow_nonneg bp _)).trans jet

/-- No factorial, basis or complex scale hidden in this table. -/
def restore {s q : ℕ} (a : Samples n κ s q) (j : ℕ) : Matrix κ Idx Poly :=
  if hj : j < s then
    fun i l => C (((Real.sqrt (2*1):ℂ)⁻¹)^(j+q)) *
      (C ((j+q).factorial : ℂ)⁻¹ * ∑ w : Fin (j+q) → Idx,
        C (a ⟨j,hj⟩ i l w) * ∏ r, X (w r))
  else 0

theorem restore_buy {s q : ℕ} (f : V → Matrix κ Idx ℂ) (z : V) (b : ℝ)
    (j : ℕ) (hj : j<s) :
    restore (buy s q f z b) j = (b:ℂ)^(j+1) • matrixTaylor 1 f z (j+q) := by
  apply Matrix.ext
  intro i l
  rw [restore,dif_pos hj,Matrix.smul_apply,smul_eq_C_mul]
  unfold matrixTaylor entryTaylor
  let v : Poly := C ((b:ℂ)^(j+1))
  let t : (Fin (j+q) → Idx) → Poly := fun w =>
    C (iteratedFDeriv ℝ (j+q) (fun y => f y i l) z (fun k => en (w k))) * ∏ k, X (w k)
  change _ * (_ * ∑ w : Fin (j+q) → Idx, C (buy s q f z b ⟨j,hj⟩ i l w) * ∏ k, X (w k)) =
    v * (_ * (_ * ∑ w, t w))
  have eq (w : Fin (j+q) → Idx) :
      C (buy s q f z b ⟨j,hj⟩ i l w) * ∏ k, X (w k) = v * t w := by
    unfold buy t v
    rw [map_mul,mul_assoc]
  simp_rw [eq]
  rw [←Finset.mul_sum]
  ring

theorem restore_smooth {s q : ℕ} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (U : Set Z) (F : Z → Samples n κ s q) (hf : ContDiffOn ℝ ∞ F U) (j : ℕ)
    (i : κ) (l : Idx) :
    SmoothCoefficientsOn U (fun z => restore (F z) j i l) := by
  by_cases hj : j<s
  · simp only [restore,dif_pos hj]
    apply SmoothCoefficientsOn.mul (SmoothCoefficientsOn.const _)
    apply SmoothCoefficientsOn.mul (SmoothCoefficientsOn.const _)
    apply SmoothCoefficientsOn.sum
    intro w _
    have read : ContDiffOn ℝ ∞ (fun z => F z ⟨j,hj⟩ i l w) U :=
      (contDiffOn_pi.mp (contDiffOn_pi.mp (contDiffOn_pi.mp
        (contDiffOn_pi.mp hf ⟨j,hj⟩) i) l) w)
    simpa only [smul_eq_C_mul] using SmoothCoefficientsOn.scale read
      (SmoothCoefficientsOn.const (∏ k, X (w k) : Poly))
  · simp only [restore,dif_neg hj]
    exact SmoothCoefficientsOn.const _

abbrev Table (n : ℕ) (κ : Type*) (s : ℕ) := Samples n κ s 2 × Samples n κ s 0 ×
  (Fin n → Samples n κ s 1)

def pay (s : ℕ) (T : PrimaryStressArrays n κ) (z : V) (b : ℝ) : Table n κ s :=
  (buy s 2 (fun y => Complex.I • T.carrier y) z b, buy s 0 T.connection z b,
    fun i => buy s 1 (T.direction i) z b)

theorem pay_norm {s J : ℕ} (T : PrimaryStressArrays n κ) (z Y : V) (d b C₀ : ℝ)
    (bp : 0 ≤ b) (cp : 0 ≤ C₀) (paid : T.Segment J s 1 z Y d b C₀) :
    ‖pay s T z b‖ ≤ C₀ := by
  change ‖(buy s 2 (fun y => Complex.I • T.carrier y) z b, buy s 0 T.connection z b,
    fun i => buy s 1 (T.direction i) z b)‖ ≤ C₀
  rw [Prod.norm_def,Prod.norm_def]
  refine max_le ?_ (max_le ?_ ((pi_norm_le_iff_of_nonneg cp).mpr fun i => ?_))
  · exact buy_norm (J:=J) (s:=s) (q:=2) (fun y => Complex.I • T.carrier y) z Y d b C₀ bp cp
      (fun j => paid.1 (j.val+1) j.isLt)
  · refine buy_norm (J:=J) (s:=s) (q:=0) T.connection z Y d b C₀ bp cp ?_
    intro j
    simpa only [Nat.add_zero,Nat.add_sub_cancel,max_eq_right (show 1 ≤ j.val+1 by omega)]
      using paid.2.2 (j.val+1) j.isLt
  · exact buy_norm (J:=J) (s:=s) (q:=1) (T.direction i) z Y d b C₀ bp cp
      (fun j => paid.2.1 (j.val+1) j.isLt i)

def chart {s : ℕ} (H : Matrix Idx Idx ℂ) (principal tangent : Idx → Matrix κ Idx ℂ)
    (data : Table n κ s) :=
  materialStressOperator 1 H (drift principal tangent H) tangent
    (restore data.1) (restore data.2.1) (fun j i => restore (data.2.2 i) j)

theorem chart_normalized (s : ℕ) (T : PrimaryStressArrays n κ) (z : V) (b : ℝ)
    (H : Matrix Idx Idx ℂ)
    (R : Matrix Idx κ ℂ) (M₀ : Matrix κ Idx ℂ)
    (L : Matrix (Fin 2) κ ℂ) (B : Idx → ℂ) (U : Matrix Idx (Fin 2) ℂ) :
    normalizedCoefficients
      (chart H (spatialEntries T.carrier z) (fun i => T.direction i z) (pay s T z b))
      R L B 1 U (b:ℂ) s =
      normalizeHistory (b:ℂ) (transportCoefficients (T.operators 1 H z) M₀ L B 1 U s R) := by
  let Q := nativeMaterialOperator 1 H z T.carrier T.connection T.direction (b:ℂ)
  refine Eq.trans (normalizedCoefficients_congr _ (normalizedOperator (b:ℂ) (T.operators 1 H z))
    R L B 1 U (b:ℂ) s ?_) (normalizedCoefficients_eq_raw (T.operators 1 H z)
      (fun k a f => stressOperators_scale 1 H z T.carrier T.connection T.direction k a f)
      R M₀ L B 1 U (b:ℂ) s)
  intro k pos small
  refine Eq.trans (b:=Q k) ?_ (nativeMaterialOperator_eq 1 H z T.carrier T.connection
    T.direction (b:ℂ) k pos)
  match k with
  | 0 => omega
  | 1 => rfl
  | l+2 =>
    have lt : l < s := by omega
    funext f
    simp only [chart,pay,Q,nativeMaterialOperator,materialStressOperator,
      restore_buy (q:=2) _ _ _ l lt,restore_buy (q:=1) _ _ _ l lt,restore_buy (q:=0) _ _ _ l lt,
      Nat.add_zero]

theorem chart_smooth {s : ℕ} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (U : Set Z) (H : Z → Matrix Idx Idx ℂ)
    (principal tangent : Z → Idx → Matrix κ Idx ℂ) (F : Z → Table n κ s)
    (mh : ∀ i j, ContDiffOn ℝ ∞ (fun z => H z i j) U)
    (ph : ∀ i a l, ContDiffOn ℝ ∞ (fun z => principal z i a l) U)
    (th : ∀ i a l, ContDiffOn ℝ ∞ (fun z => tangent z i a l) U)
    (smooth : ContDiffOn ℝ ∞ F U) (k : ℕ) (f : Z → Idx → Poly) (hf : SmoothColumnOn U f) :
    SmoothColumnOn U (fun z => chart (H z) (principal z) (tangent z) (F z) k (f z)) := by
  have hd (i a l) : ContDiffOn ℝ ∞
      (fun z => drift (principal z) (tangent z) (H z) i a l) U := by
    simp only [drift,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact (ph i a l).add (ContDiffOn.sum (fun t _ => (mh t i).mul (th t a l)))
  exact materialStressOperator_smooth 1 H
    (fun z => drift (principal z) (tangent z) (H z)) tangent
    (fun z => restore (F z).1) (fun z => restore (F z).2.1)
    (fun z j i => restore ((F z).2.2 i) j) k mh hd th
    (fun r _ => restore_smooth U _ smooth.fst r)
    (fun r _ => restore_smooth U _ smooth.snd.fst r)
    (fun r _ i => restore_smooth U _ (contDiffOn_pi.mp smooth.snd.snd i) r)
    k le_rfl f hf


variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
local notation "HN" => Matrix (Fin n) (Fin n) ℂ
local notation "Cols" => Fin n → MvPolynomial (Fin n) ℂ
local notation "Wide" => Fin n → Matrix κ (Fin n) ℂ

/-- Purchase all normalized histories in a single compact parameter
body.  The derivative rows may vary with both the installed map and the
mesh: the bound sees their *weighted* entries, never the bare derivatives.
The first operator, R, left, B, projected U and the Hessian are the
finite width-free data. No prices of a late selected list are required. -/
theorem table_price (K : Set Z) (ck : IsCompact K)
    (s J : ℕ) (C₀ : ℝ) (cp : 0 ≤ C₀)
    (H : Z → HN) (A V₀ : Z → Wide)
    (R : Z → Matrix Idx κ ℂ) (L : Z → Matrix (Fin 2) κ ℂ)
    (B : Z → Idx → ℂ) (U : Z → Matrix Idx (Fin 2) ℂ)
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z => H z i j) K)
    (hA : ∀ i a j,ContDiffOn ℝ ∞ (fun z => A z i a j) K)
    (hV : ∀ i a j,ContDiffOn ℝ ∞ (fun z => V₀ z i a j) K)
    (hR : ∀ i a,ContDiffOn ℝ ∞ (fun z => R z i a) K)
    (hL : ∀ a i,ContDiffOn ℝ ∞ (fun z => L z a i) K)
    (hB : ∀ i,ContDiffOn ℝ ∞ (fun z => B z i) K)
    (hU : ∀ i a,ContDiffOn ℝ ∞ (fun z => U z i a) K)
    (pos : ∀ z ∈ K,(twoColumnGram (U z)).PosDef)
    (reserve : ∀ z ∈ K,∀ u ≤ 3*s+n,∀ v ≤ 3*s+n,
      ((u:ℝ)+1)*spectralPlus (gramCross (U z)) (gramDet (U z))+
        ((v:ℝ)+1)*spectralMinus (gramCross (U z)) (gramDet (U z)) ≠ 0) :
    ∃ M ≥ (0:ℝ), ∀ p ∈ K, ∀ (T : PrimaryStressArrays n κ) (z Y : V) (d b : ℝ),
      b ∈ Icc (0:ℝ) 1 → T.Segment J s 1 z Y d b C₀ →
      spatialEntries T.carrier z = A p → (fun i => T.direction i z)=V₀ p →
      ∀ matrix : Matrix κ Idx ℂ,
      let vs := transportCoefficients (T.operators 1 (H p) z) matrix (L p) (B p) 1 (U p) s (R p)
      GradedCoefficients vs → ∀ y : V,
        PrimaryColumnJets J 1 (H p) y b vs (M*(1+‖y‖)^(3*s+1)) := by
  let E := Z × Table n κ s × ℝ
  let W : Set E := K ×ˢ closedBall 0 C₀ ×ˢ Icc (0:ℝ) 1
  have cw : IsCompact W := ck.prod ((isCompact_closedBall _ _).prod isCompact_Icc)
  have maps : MapsTo (fun q : E => q.1) W K := fun _ h => h.1
  let Q := fun q : E => chart (H q.1) (A q.1) (V₀ q.1) q.2.1
  let fs := materialCoefficients Q (fun q => R q.1) (fun q => L q.1) (fun q => B q.1)
    1 (fun q => U q.1) (fun q => (q.2.2:ℂ)) s
  have hm (i j : Idx) : ContDiffOn ℝ ∞ (fun q : E => H q.1 i j) W :=
    (hH i j).comp contDiffOn_fst maps
  have smooth : ∀ f ∈ fs, SmoothColumnOn W f := by
    refine materialCoefficients_smooth s Q (fun q => R q.1) (fun q => L q.1) (fun q => B q.1) 1
      zero_lt_one (fun q => U q.1) (fun q => (q.2.2:ℂ)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ s le_rfl
    · intro l _ _ f hf
      exact chart_smooth W (fun q => H q.1) (fun q => A q.1) (fun q => V₀ q.1) (fun q => q.2.1)
        hm (fun i a j => (hA i a j).comp contDiffOn_fst maps)
        (fun i a j => (hV i a j).comp contDiffOn_fst maps) contDiffOn_snd.fst l f hf
    · exact fun i a => (hR i a).comp contDiffOn_fst maps
    · exact fun i a => (hL i a).comp contDiffOn_fst maps
    · exact fun i => (hB i).comp contDiffOn_fst maps
    · exact fun i a => (hU i a).comp contDiffOn_fst maps
    · exact Complex.ofRealCLM.contDiff.comp_contDiffOn contDiffOn_snd.snd
    · exact fun q hq => pos q.1 hq.1
    · simpa only [Fintype.card_fin] using
        (show ∀ q ∈ W,∀ u ≤ 3*s+n,∀ v ≤ 3*s+n,
          ((u:ℝ)+1)*spectralPlus (gramCross (U q.1)) (gramDet (U q.1))+
            ((v:ℝ)+1)*spectralMinus (gramCross (U q.1)) (gramDet (U q.1)) ≠ 0 from
              fun q hq => reserve q.1 hq.1)
  obtain ⟨M,mn,price⟩ := compact_column_spatial_jet W cw fs (fun q => H q.1) 1 J (3*s) smooth hm
  refine ⟨M,mn,?_⟩
  intro p hp T z Y d b hb seg principal tangent matrix vs graded y f hf i
  let q : E := (p,pay s T z b,b)
  have hq : q ∈ W := by
    refine ⟨hp,?_,hb⟩
    simpa only [mem_closedBall,dist_zero_right] using pay_norm T z Y d b C₀ hb.1 cp seg
  have degree := normalizeHistory_member_degree (b:ℂ) vs s
    (transportCoefficients_length (T.operators 1 (H p) z) matrix (L p) (B p) 1 (U p) s (R p))
    graded f hf
  have same : fs.map (fun g => g q) = normalizeHistory (b:ℂ) vs := by
    unfold fs
    rw [materialCoefficients_eval]
    have core := chart_normalized s T z b (H p) (R p) matrix (L p) (B p) (U p)
    rw [principal,tangent] at core
    exact core
  rw [←same] at hf
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
  exact price g hg q hq degree y i

#print axioms table_price


section Prepay
open Manifold IsManifold Bundle
variable {M : Type*} [TopologicalSpace M]
    [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [T2Space M]
variable {k : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] {Z₀ : Type*} [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {t : ℝ // 0 < t}

/-- Keep the real order of purchases. The compact input and all prices
precede the failed physical stage. This theorem has no cap selected after
the graph: the whole width interval 0<b≤1 works on each paid chart. -/
theorem chart_history_price
    (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (freq : Set (StrongDual ℝ V)) (mat : Set (Idx → Idx → ℝ))
    (cf : IsCompact freq) (cm : IsCompact mat) (back P A₀ L₁ ρ : ℝ)
    (pn : 0 ≤ P) (an : 0 ≤ A₀) (rp : 0 < ρ) (J s : ℕ)
    (K : Set Z) (ck : IsCompact K)
    (H : Z → HN) (A V₀ : Z → Wide)
    (R : Z → Matrix Idx κ ℂ) (L : Z → Matrix (Fin 2) κ ℂ)
    (B : Z → Idx → ℂ) (U : Z → Matrix Idx (Fin 2) ℂ)
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z => H z i j) K)
    (hA : ∀ i a j,ContDiffOn ℝ ∞ (fun z => A z i a j) K)
    (hV : ∀ i a j,ContDiffOn ℝ ∞ (fun z => V₀ z i a j) K)
    (hR : ∀ i a,ContDiffOn ℝ ∞ (fun z => R z i a) K)
    (hL : ∀ a i,ContDiffOn ℝ ∞ (fun z => L z a i) K)
    (hB : ∀ i,ContDiffOn ℝ ∞ (fun z => B z i) K)
    (hU : ∀ i a,ContDiffOn ℝ ∞ (fun z => U z i a) K)
    (pos : ∀ z ∈ K,(twoColumnGram (U z)).PosDef)
    (reserve : ∀ z ∈ K,∀ u ≤ 3*s+n,∀ v ≤ 3*s+n,
      ((u:ℝ)+1)*spectralPlus (gramCross (U z)) (gramDet (U z))+
        ((v:ℝ)+1)*spectralMinus (gramCross (U z)) (gramDet (U z)) ≠ 0) :

    ∃ C₀ ≥ (0:ℝ), ∃ A₁ ≥ (0:ℝ),
      ∀ {F : M → Y} {e : OpenPartialHomeomorph M V} {σ : ℝ}
      (N : NormalMeanChart S k F e σ), N.stress=j →
      ∀ {o : V} (c : KernelAtlasChart N.row (N.row o).ker o),
      c.domain ⊆ N.domain →
      ∀ (basis : Module.Basis κ ℝ (N.row o).ker),
      let G := F ∘ (e.symm : V → M)
      Module.finrank ℝ S = Module.finrank ℝ (CriticalEmbedding.E k) + n →
      (∀ y ∈ N.domain, Injective (fderiv ℝ G y)) →
      ∀ (T : OrdinaryRecursionMaterial N c Z₀)
        {τ : Type*} [Fintype τ] [DecidableEq τ] (probe : Matrix τ κ ℂ)
        (cols : Matrix Idx τ ℂ) (p : Z₀) (hd : p ∈ T.domain),
      let vs := T.history basis probe cols s p hd
      let W := T.coframe p hd
      let z := T.center p
      let B₀ := nativeRoot (T.hessian p)
      let material := (T.arrays basis p).inCoframe W B₀
      (∀ y ∈ (T.symbol basis p).mulVecLin.range,
        T.symbol basis p *ᵥ (OrdinaryRecursionMaterial.sectionAt T basis probe cols p *ᵥ y) = y) →
      (∃ h ∈ K, whitenedHessian (T.hessian p) = H h ∧
        spatialEntries material.carrier (W z) = A h ∧
        (fun i => material.direction i (W z)) = V₀ h ∧
        OrdinaryRecursionMaterial.sectionAt T basis probe cols p = R h ∧
        T.left basis p = L h ∧ nativeRightColumn (T.rightMark p) = B h ∧
        T.projected basis p = U h) →
      T.frequency p ∈ freq → (fun i t => B₀ i t) ∈ mat →
      ‖W.symm.toContinuousLinearMap‖ ≤ back →
      (∀ a, ‖c.inclusion z (basis a)‖ ≤ A₀) →
      ∀ x : V, ∀ Ω : Set V, Ω ⊆ N.domain →
      (∀ t ∈ Icc (0:ℝ) 1, z+t • (x-z) ∈ Ω) →
      ∀ d b : Pos, (b:ℝ) ≤ 1 →
      WeightedJetBound (J+s) b Ω (graphMaterialProjection N) P →
      WeightedJetBound (J+s) b Ω (fderiv ℝ (graphMaterialProjection N)) P →
      ∀ scale : ℝ, scale ≠ 0 →
      (∀ y ∈ Ω, ∀ v : V, ρ*‖v‖ ≤ ‖scale • fderiv ℝ G y v‖) →
      ForcingJet (J+s+1) b N.domain Ω (scale • fderiv ℝ G) L₁ →
      let obs := primaryNormalized 1 (W z) d (W x)
      vs.length=s+1 ∧ CoefficientsVanish (T.operator basis p hd) vs ∧
      material.Segment J s 1 (W z) obs d b C₀ ∧
      PrimaryColumnJets J 1 (whitenedHessian (T.hessian p)) obs b vs
        (A₁*(1+‖obs‖)^(3*s+1)) := by
  obtain ⟨C₀,cp,segment⟩ := freshRadial_transport_of_derivative (n:=n) (S:=S) (M:=M) (k:=k) (κ:=κ)
    j freq mat cf cm back P A₀ L₁ ρ pn an rp J s
  obtain ⟨A₁,ap,price⟩ := table_price K ck s J C₀ cp H A V₀ R L B U hH hA hV hR hL hB hU pos reserve
  refine ⟨C₀,cp,A₁,ap,?_⟩
  intro F e σ N same o c sub basis G balance imm T τ _ _ probe cols p hd vs W z B₀ material
    sectionEq member hξ root backW incl x Ω inside ray d b small proj diff scale live lower jet obs
  obtain ⟨h,hh,eqH,eqA,eqV,eqR,eqL,eqB,eqU⟩ := member
  have divisor : T.Divisors basis s p := by
    intro u hu v hv
    dsimp only
    rw [eqU]
    exact reserve h hh u hu v hv
  have history := T.history_equations basis probe cols sub balance s p hd divisor sectionEq
  have paid : material.Segment J s 1 (W z) obs d b C₀ :=
    segment N same c basis z x Ω inside ray incl _ hξ B₀ root W backW d b proj diff scale live imm lower jet
  refine ⟨history.1,history.2.2,paid,?_⟩
  have cash := price h hh material (W z) obs d b ⟨b.property.le,small⟩ paid eqA eqV
    (T.symbol basis p)
  rw [←eqH,←eqR,←eqL,←eqB,←eqU] at cash
  exact cash history.2.1 obs

#print axioms chart_history_price
end Prepay

#print axioms pay_norm
#print axioms chart_normalized
#print axioms chart_smooth
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.FreshTable
end
