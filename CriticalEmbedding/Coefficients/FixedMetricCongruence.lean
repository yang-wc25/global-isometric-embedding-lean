import CriticalEmbedding.Coefficients.AffineMetricIncidence
import CriticalEmbedding.Coefficients.IntegralSparseWindow

/-!
# Prescribed metric after the numerical characters have been fixed

For a fixed numerical coefficient matrix C the actual first table is
X C, where X consists of the original scalar firsts. In the affine
Gram equation the sparse witness D pulls back to C D Cᵀ. This pullback
may be dense or singular. It is charged only through its original
sparse parameters. At a solution, positivity gives a right inverse
using X on the tested real plane, for every choice of C.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Matrix Set MeasureTheory Module Continuation Function
open scoped BigOperators Classical ContDiff Topology

private local instance metricMatrixNorm {I J K : Type*} [Fintype I] [Fintype J] [NormedAddCommGroup K] :
    NormedAddCommGroup (Matrix I J K) := inferInstanceAs (NormedAddCommGroup (I → J → K))

private local instance metricMatrixSpace {I J K 𝕜 : Type*} [Fintype I] [Fintype J] [NormedField 𝕜]
    [NormedAddCommGroup K] [NormedSpace 𝕜 K] : NormedSpace 𝕜 (Matrix I J K) :=
  inferInstanceAs (NormedSpace 𝕜 (I → J → K))

section Realization

variable {n d v : ℕ} {O U A L B R J S : Type*} [Fintype O] [Fintype U] [Fintype A] [Fintype L]
  [Fintype B] [Fintype R] [Fintype J] [Fintype S]

def rawElementaryMatrix (e : Fin d ≃ S) : (S → Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin d) ℝ := by
  change (S → Fin n → ℝ) →L[ℝ] (Fin n → Fin d → ℝ)
  exact ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj (e j) : (S → Fin n → ℝ) →L[ℝ] (Fin n → ℝ))

theorem rawElementaryMatrix_onto (e : Fin d ≃ S) : Surjective (rawElementaryMatrix (n := n) e) := by
  intro X
  refine ⟨fun j i => X i (e.symm j),?_⟩
  ext i j
  change X i (e.symm (e j)) = X i j
  rw [e.symm_apply_apply]

def physicalCoefficientColumns (e : Fin d ≃ RegisteredInputs L R U J)
    (ord : Fin v ≃ RegisteredNames O A B J) (w : JointNumberSpace O U A L B R) : Matrix (Fin d) (Fin v) ℝ :=
  (registerCoefficientMatrix (J := J) (fun i l => w (.inl (i,l))) (fun i r => w (.inr (.inl (i,r))))
    (fun i u => w (.inr (.inr (.inl (i,u))))) (fun i l => w (.inr (.inr (.inr (.inl (i,l))))))
    (fun i r => w (.inr (.inr (.inr (.inr (i,r))))))).transpose.submatrix e ord

private theorem transposed_product_entry {P Q : Type*} [Fintype Q] {a : ℕ}
    (C : Matrix P Q ℝ) (x : Q → Fin a → ℝ) (y : P → Fin a → ℝ)
    (eq : C*Matrix.of x=Matrix.of y) (j : P) (i : Fin a) :
    (∑ u,x u i*C j u)=y j i := by
  calc
    _ = ∑ u,C j u*x u i := Finset.sum_congr rfl (fun u _ => mul_comm _ _)
    _ = _ := congrArg (fun D : Matrix P (Fin a) ℝ => D j i) eq

theorem rawElementary_physicalColumns (e : Fin d ≃ RegisteredInputs L R U J)
    (ord : Fin v ≃ RegisteredNames O A B J) (w : JointNumberSpace O U A L B R)
    (α : RegisteredInputs L R U J → Fin n → ℝ) :
    rawElementaryMatrix e α*physicalCoefficientColumns e ord w = realSparseMaterialColumns ord w α := by
  let l₀ := fun (i : O) (l : L) => w (.inl (i,l))
  let r₀ := fun (i : O) (r : R) => w (.inr (.inl (i,r)))
  let u₀ := fun (i : O) (u : U) => w (.inr (.inr (.inl (i,u))))
  let l₁ := fun (i : A) (l : L) => w (.inr (.inr (.inr (.inl (i,l)))))
  let r₁ := fun (i : B) (r : R) => w (.inr (.inr (.inr (.inr (i,r)))))
  let C₀ := registerCoefficientMatrix (J := J) l₀ r₀ u₀ l₁ r₁
  let P := registerSynthesis l₀ r₀ u₀ l₁ r₁ α
  have hC : C₀*Matrix.of α = Matrix.of P := registerCoefficientMatrix_mul l₀ r₀ u₀ l₁ r₁ α
  ext i j
  have hsample := congrArg (fun y : RegisteredNames O A B J → Fin n → ℝ => y (ord j) i)
    (registeredSampleMap_apply l₀ r₀ u₀ l₁ r₁ α)
  calc
    _ = ∑ u : Fin d, α (e u) i*C₀ (ord j) (e u) := rfl
    _ = ∑ u : RegisteredInputs L R U J, α u i*C₀ (ord j) u :=
      e.sum_comp (fun u : RegisteredInputs L R U J => α u i*C₀ (ord j) u)
    _ = P (ord j) i := transposed_product_entry C₀ α P hC (ord j) i
    _ = _ := hsample.symm

end Realization

section TransposedFrame

variable {m n a v : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private def leftFrameCLM (T : Matrix (Fin a) (Fin n) ℝ) :
    Matrix (Fin n) (Fin m) ℝ →L[ℝ] Matrix (Fin a) (Fin m) ℝ :=
  (show Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] Matrix (Fin a) (Fin m) ℝ from
    { toFun := fun Z => T*Z
      map_add' := Matrix.mul_add T
      map_smul' := by intro s Z; simp only [Matrix.mul_smul, RingHom.id_apply] }).toContinuousLinearMap

private theorem leftFrameCLM_onto (T : Matrix (Fin a) (Fin n) ℝ) (hT : T.rank = a) :
    Surjective (leftFrameCLM (m := m) T) := by
  intro Y
  exact fillRegister T (by simpa using hT) Y

private theorem smoothFrameProduct {b c d : ℕ} (U : Set X)
    (F : X → Matrix (Fin b) (Fin c) ℝ) (G : X → Matrix (Fin c) (Fin d) ℝ)
    (hF : ContDiffOn ℝ ∞ F U) (hG : ContDiffOn ℝ ∞ G U) :
    ContDiffOn ℝ ∞ (fun x => F x*G x) U := by
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  change ContDiffOn ℝ ∞ (fun x => ∑ u : Fin c,F x i u*G x u j) U
  exact ContDiffOn.sum fun u _ => (contDiffOn_pi.mp (contDiffOn_pi.mp hF i) u).mul
    (contDiffOn_pi.mp (contDiffOn_pi.mp hG u) j)

private theorem smoothFrameTranspose {b c : ℕ} (U : Set X) (F : X → Matrix (Fin b) (Fin c) ℝ)
    (hF : ContDiffOn ℝ ∞ F U) : ContDiffOn ℝ ∞ (fun x => (F x).transpose) U :=
  contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => contDiffOn_pi.mp (contDiffOn_pi.mp hF j) i

private theorem smoothGraphPlane (e : (Fin a ⊕ Fin m) ≃ Fin n) :
    ContDiff ℝ ∞ (materialGraphPlane (K := ℝ) e) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  obtain ⟨s,rfl⟩ := e.surjective j
  cases s with
  | inl s =>
    simp only [materialGraphPlane,Matrix.submatrix_apply,id_eq,Equiv.symm_apply_apply,Matrix.fromCols_apply_inl]
    exact contDiff_const
  | inr s =>
    simp only [materialGraphPlane,Matrix.submatrix_apply,id_eq,Equiv.symm_apply_apply,Matrix.fromCols_apply_inr]
    exact (contDiff_apply ℝ (fun _ : Fin m => ℝ) s).comp (contDiff_apply ℝ (fun _ : Fin a => Fin m → ℝ) i)

private theorem realGraphPlaneRank (e : (Fin a ⊕ Fin m) ≃ Fin n) (T : Matrix (Fin a) (Fin m) ℝ) :
    (materialGraphPlane e T).rank = a := by
  obtain ⟨R,hR⟩ := materialGraphPlane_rightInverse e T
  have h := Matrix.rank_mul_le_left (materialGraphPlane e T) R
  rw [hR,Matrix.rank_one,Fintype.card_fin] at h
  exact le_antisymm (by simpa using (materialGraphPlane e T).rank_le_card_height) h

private theorem affineCongruence_reduce (T : Matrix (Fin a) (Fin n) ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin v) ℝ) (D : Matrix (Fin v) (Fin v) ℝ)
    (B : Matrix (Fin a) (Fin a) ℝ) (hB : B.det ≠ 0)
    (h : ((B*T)*P)*D*((B*T)*P).transpose = -((B*T)*G*(B*T).transpose)) :
    (T*P)*D*(T*P).transpose = -(T*G*T.transpose) := by
  let A := P*D*P.transpose + G
  have he (H : Matrix (Fin a) (Fin n) ℝ) :
      H*A*H.transpose = (H*P)*D*(H*P).transpose + H*G*H.transpose := by
    simp only [A,Matrix.mul_add,Matrix.add_mul,Matrix.transpose_mul,Matrix.mul_assoc]
  have hz : (B*T)*A*(B*T).transpose = 0 := by rw [he,h,neg_add_cancel]
  have hh := (replaceMaterialPlaneInGram B hB T (1 : Matrix (Fin n) (Fin n) ℝ) A).mp (by simpa using hz)
  have hz' : T*A*T.transpose = 0 := by simpa using hh
  exact eq_neg_of_add_eq_zero_left ((he T).symm.trans hz')

end TransposedFrame

section AllRealPlanes

variable {p n a d v : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- A point of the real Grassmann chart consumes exactly a(n−a)
real coordinates. The fixed rows consume no numerical coordinates. -/
theorem fixedMetricAllPlaneBill (C n a : ℕ)
    (hn : max 600 (largeProjectedSparseRealBill (C+3)).choose ≤ n) (ha : n-2 ≤ a) (han : a ≤ n) :
    n+n/20+C*(Nat.sqrt n+1)+a*(n-a)+C*n*(Nat.sqrt n+1) < (a+1).choose 2 := by
  have h₀ : 600 ≤ n := (le_max_left _ _).trans hn
  have h := absoluteAffineMetricBill (C+3) n ((le_max_right _ _).trans hn)
  have hplane := Nat.mul_le_mul han (show n-a ≤ 2 by omega)
  have hk : commonProjectionWidth n ≤ a := by dsimp [commonProjectionWidth,selectedRegisterWidth]; omega
  have hchoose : (commonProjectionWidth n+1).choose 2 ≤ (a+1).choose 2 := by
    simp only [Nat.choose_two_right,Nat.add_sub_cancel]
    exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) hk)
  have hpad : 2*n ≤ 3*n*(Nat.sqrt n+1) := by nlinarith [Nat.zero_le (n*Nat.sqrt n)]
  nlinarith

/-- For any fixed numerical table, including an integer table, the full
affine bad projection on *all real planes* of the indicated dimension.
The central stress is the pullback through C; D remains the marked sparse
witness. Only the original independent raw firsts must vary freely. -/
theorem fixedMetric_allRealPlanes_projection_null (C₀ : Matrix (Fin d) (Fin v) ℝ)
    (star : Fin v → Finset (Fin v)) (V : Set X) (hV : IsOpen V)
    (g : X → Matrix (Fin n) (Fin n) ℝ) (hgs : ∀ x, (g x).IsSymm)
    (hpos : ∀ x ∈ V, (g x).PosDef) (hg : ContDiffOn ℝ ∞ g V)
    (raw : (Fin p → ℝ) × X → Matrix (Fin n) (Fin d) ℝ) (hs : ContDiffOn ℝ ∞ raw (univ ×ˢ V))
    (hsub : ∀ t x, x ∈ V → Surjective (fderiv ℝ (fun u => raw (u,x)) t))
    (hfee : Module.finrank ℝ X + a*(n-a) + (∑ i : Fin v, (star i).card) < (a+1).choose 2) :
    volume (Prod.fst '' {z ∈ univ ×ˢ V | ∃ H : Matrix (Fin a) (Fin n) ℝ, H.rank = a ∧
      ∃ D : Matrix (Fin v) (Fin v) ℝ, D.IsSymm ∧ (∀ i j, j ∉ star i → D i j = 0) ∧
        (H*(raw z*C₀))*D*(H*(raw z*C₀)).transpose = -(H*g z.2*H.transpose)}) = 0 := by
  let Grass := Matrix (Fin a) (Fin (n-a)) ℝ
  let W := V ×ˢ (univ : Set Grass)
  let π := fun z : (Fin p → ℝ) × (X × Grass) => (z.1,z.2.1)
  let T := fun (j : Fin a ↪ Fin n) (u : Grass) => materialGraphPlane (completeFirstPivot j).choose u
  let Y := fun (j : Fin a ↪ Fin n) (z : (Fin p → ℝ) × (X × Grass)) => T j z.2.2 * raw (π z)
  let G := fun (j : Fin a ↪ Fin n) (x : X × Grass) => T j x.2*g x.1*(T j x.2).transpose
  let E := fun u : AffineGraphSlot star → ℝ => C₀*affineGraphWitness star u*C₀.transpose
  let bad := fun j : Fin a ↪ Fin n => {z ∈ univ ×ˢ W | (G j z.2).PosDef ∧
    Surjective (fderiv ℝ (fun t => Y j (t,z.2)) z.1) ∧ ∃ u : AffineGraphSlot star → ℝ,
      Y j z*E u*(Y j z).transpose = -(G j z.2)}
  have hW : IsOpen W := hV.prod isOpen_univ
  have hπ : ContDiff ℝ ∞ π := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hr := hs.comp hπ.contDiffOn (show MapsTo π (univ ×ˢ W) (univ ×ˢ V) from
    fun z hz => ⟨mem_univ _,hz.2.1⟩)
  have hT (j : Fin a ↪ Fin n) : ContDiff ℝ ∞ (T j) := smoothGraphPlane _
  have hsym (u : AffineGraphSlot star → ℝ) : (E u).IsSymm := by
    have h := affineGraphWitness_symm star u
    change (affineGraphWitness star u).transpose = affineGraphWitness star u at h
    change (C₀*affineGraphWitness star u*C₀.transpose).transpose = _
    simp only [E,Matrix.transpose_mul,Matrix.transpose_transpose,h,Matrix.mul_assoc]
  have hsmE : ContDiff ℝ ∞ E := by
    rw [← contDiffOn_univ]
    let U : Set (AffineGraphSlot star → ℝ) := univ
    have smoothPi : ContDiff ℝ ∞ (fun t : AffineGraphSlot star → ℝ =>
        (affineGraphWitness star t : Fin v → Fin v → ℝ)) := smooth_affineGraphWitness star
    have sW : ContDiffOn ℝ ∞ (fun t : AffineGraphSlot star → ℝ =>
        (affineGraphWitness star t : Fin v → Fin v → ℝ)) U := smoothPi.contDiffOn
    have left : ContDiffOn ℝ ∞ (fun t : AffineGraphSlot star → ℝ => C₀*affineGraphWitness star t) U :=
      smoothFrameProduct U (fun _ => C₀) (affineGraphWitness star) contDiffOn_const sW
    exact smoothFrameProduct U (fun t => C₀*affineGraphWitness star t) (fun _ => C₀.transpose) left contDiffOn_const
  have hcost : Module.finrank ℝ (X × Grass) + Module.finrank ℝ (AffineGraphSlot star → ℝ) < (a+1).choose 2 := by
    have hgrass : Module.finrank ℝ Grass = a*(n-a) := by
      change Module.finrank ℝ (Matrix (Fin a) (Fin (n-a)) ℝ) = _
      simp only [Module.finrank_matrix,Module.finrank_self,Fintype.card_fin,mul_one]
    rwa [Module.finrank_prod,hgrass,affineGraphWitness_finrank]
  have hnul (j : Fin a ↪ Fin n) : volume (Prod.fst '' bad j) = 0 := by
    have hGsym (x : X × Grass) : (G j x).IsSymm := by
      have h := hgs x.1
      change (g x.1).transpose = g x.1 at h
      change (T j x.2*g x.1*(T j x.2).transpose).transpose = _
      simp only [G,Matrix.transpose_mul,Matrix.transpose_transpose,h,Matrix.mul_assoc]
    have ht := (hT j).comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : X × Grass → Grass))
    have hG := smoothFrameProduct W _ _ (smoothFrameProduct W _ _ ht.contDiffOn
      (hg.comp contDiff_fst.contDiffOn (fun _ hx => hx.1))) (smoothFrameTranspose W _ ht.contDiffOn)
    have hY := smoothFrameProduct (univ ×ˢ W) _ _
      ((hT j).comp (contDiff_snd.comp contDiff_snd)).contDiffOn hr
    exact markedAffineMetric_projection_null E hsym hsmE W hW (G j) hGsym hG (Y j) hY hcost
  apply measure_mono_null _ (measure_iUnion_null hnul)
  rintro _ ⟨z,⟨hz,H,hH,D,hD,hsupp,hzero⟩,rfl⟩
  obtain ⟨j,P,hB,hHP⟩ := exists_materialGraphPlane H hH
  obtain ⟨u,hu⟩ := affineGraphWitness_covers star D hD hsupp
  have hTfull := realGraphPlaneRank (completeFirstPivot j).choose P
  have hgpos := restrictedMetric_posDef (g z.2) (hpos z.2 hz.2) (T j P) hTfull
  have hd := (hs.contDiffAt ((isOpen_univ.prod hV).mem_nhds hz)).differentiableAt (by simp)
  have hrd := hd.comp z.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2).differentiableAt
  let B := leftFrameCLM (m := d) (T j P)
  have hrow : Surjective (fderiv ℝ (fun t => Y j (t,z.2,P)) z.1) := by
    have he : fderiv ℝ (fun t => Y j (t,z.2,P)) z.1 = B.comp (fderiv ℝ (fun t => raw (t,z.2)) z.1) :=
      (B.hasFDerivAt.comp z.1 hrd.hasFDerivAt).fderiv
    rw [he]
    exact (leftFrameCLM_onto _ hTfull).comp (hsub z.1 z.2 hz.2)
  have hHP' : H = (H.submatrix id j)*T j P := hHP
  have htransfer := affineCongruence_reduce (T j P) (g z.2) (raw z*C₀) D (H.submatrix id j)
    hB (by simpa only [← hHP'] using hzero)
  refine mem_iUnion.mpr ⟨j,(z.1,z.2,P),⟨⟨mem_univ _,hz.2,mem_univ _⟩,hgpos,hrow,u,?_⟩,rfl⟩
  change (T j P*raw z)*(C₀*affineGraphWitness star u*C₀.transpose)*(T j P*raw z).transpose =
    -(T j P*g z.2*(T j P).transpose)
  rw [hu]
  simpa only [Matrix.transpose_mul,Matrix.mul_assoc] using htransfer

end AllRealPlanes

section PhysicalElection

open Manifold CriticalEmbedding.Incidence
open scoped AtlasParameterInstances

variable {E H M S N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [Fintype S] [Fintype N]
  {a n p v d : ℕ}

private def fixedMetricRaw (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
    (f₀ : N → M → ℝ) (b : Module.Basis (Fin n) ℝ E) (names : S ↪ N) (e : Fin d ≃ S) (c : M)
    (z : (Fin p → ℝ) × E) :=
  rawElementaryMatrix e (affineRestrictedElementaryReadings atlas f₀ b names
    (Equiv.refl (Fin n)).toEmbedding c (coords z.1,z.2))

private theorem fixedMetricRaw_regular (atlas : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N) (f₀ : N → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Module.Basis (Fin n) ℝ E) (names : S ↪ N)
    (e : Fin d ≃ S) (c : M) :
    let V := (extChartAt I c).target
    let raw := fixedMetricRaw atlas coords f₀ b names e c
    ContDiffOn ℝ ∞ raw (univ ×ˢ V) ∧ ∀ t x, x ∈ V → Surjective (fderiv ℝ (fun u => raw (u,x)) t) := by
  let V := (extChartAt I c).target
  let h := affineRestrictedElementaryReadings_regular atlas f₀ hf b names (Equiv.refl (Fin n)).toEmbedding c
  let L := rawElementaryMatrix (n := n) e
  let read := affineRestrictedElementaryReadings atlas f₀ b names (Equiv.refl (Fin n)).toEmbedding c
  let π := fun z : (Fin p → ℝ) × E => (coords z.1,z.2)
  have hπ : ContDiff ℝ ∞ π := (coords.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have maps : MapsTo π ((univ : Set (Fin p → ℝ)) ×ˢ V) (univ ×ˢ V) :=
    fun _ hz => ⟨mem_univ _,hz.2⟩
  constructor
  · exact L.contDiff.comp_contDiffOn (h.1.comp hπ.contDiffOn maps)
  · intro t x hx
    have ht : (coords t,x) ∈ univ ×ˢ V := ⟨mem_univ _,hx⟩
    have hs : DifferentiableAt ℝ read (coords t,x) := (h.1.contDiffAt ((isOpen_univ.prod (isOpen_extChartAt_target (I := I) c)).mem_nhds ht)).differentiableAt
      (by simp)
    have hfix : HasFDerivAt (fun u : FiniteJetParameters atlas N => (u,x))
        (ContinuousLinearMap.inl ℝ (FiniteJetParameters atlas N) E) (coords t) :=
      hasFDerivAt_prodMk_left _ _
    have hd : DifferentiableAt ℝ (read ∘ fun u : FiniteJetParameters atlas N => (u,x)) (coords t) :=
      hs.comp (coords t) hfix.differentiableAt
    have he := ((L.hasFDerivAt.comp (coords t) hd.hasFDerivAt).comp t coords.toContinuousLinearMap.hasFDerivAt).fderiv
    change Surjective (fderiv ℝ (((fun u => L u) ∘ read ∘ fun u => (u,x)) ∘ fun u => coords u) t)
    rw [he]
    exact ((rawElementaryMatrix_onto e).comp (h.2 (coords t) x hx)).comp coords.surjective

variable {O U A L B R J : Type*} [Fintype O] [Fintype U] [Fintype A] [Fintype L] [Fintype B]
  [Fintype R] [Fintype J]

/-- The raw exceptional set is removed for every member of a countable
numerical library before a numerical entry is selected. Points, real
planes and graph witnesses may be chosen subsequently and may depend
on the perturbation. -/
theorem ae_fixedNumericalMetricLibrary {K : Type*} [Countable K]
    (C : ℕ) (hn : max 600 (largeProjectedSparseRealBill (C+3)).choose ≤ n)
    (ha : n-2 ≤ a) (han : a ≤ n) (weights : K → JointNumberSpace O U A L B R)
    (e : Fin d ≃ RegisteredInputs L R U J) (ord : Fin v ≃ RegisteredNames O A B J)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
    (f₀ : N → M → ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ j)) (b : Module.Basis (Fin n) ℝ E)
    (names : RegisteredInputs L R U J ↪ N) (g : atlas.centers → E → Matrix (Fin n) (Fin n) ℝ)
    (hsym : ∀ c x, (g c x).IsSymm) (hg : ∀ c, ContDiffOn ℝ ∞ (g c) (extChartAt I (c : M)).target)
    (hpos : ∀ c : atlas.centers, ∀ x ∈ (extChartAt I (c : M)).target, (g c x).PosDef) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ k : K, ∀ c : atlas.centers, ∀ x ∈ (extChartAt I (c : M)).target,
      ∀ H₀ : Matrix (Fin a) (Fin n) ℝ, H₀.rank = a → ∀ star : Fin v → Finset (Fin v),
        (∑ i, (star i).card) ≤ C*n*(Nat.sqrt n+1) →
        let α := affineRestrictedElementaryReadings atlas f₀ b names (Equiv.refl (Fin n)).toEmbedding
          (c : M) (coords t,x)
        let Y := H₀*realSparseMaterialColumns ord (weights k) α
        ∀ D : Matrix (Fin v) (Fin v) ℝ, D.IsSymm → (∀ i j, j ∉ star i → D i j = 0) →
          Y*D*Y.transpose ≠ -(H₀*g c x*H₀.transpose) := by
  let Graph := {s : Fin v → Finset (Fin v) // (∑ i, (s i).card) ≤ C*n*(Nat.sqrt n+1)}
  let raw := fun c : atlas.centers => fixedMetricRaw atlas coords f₀ b names e (c : M)
  let Cw := fun k => physicalCoefficientColumns e ord (weights k)
  let bad := fun (k : K) (c : atlas.centers) (s : Graph) => Prod.fst '' {z ∈ univ ×ˢ (extChartAt I (c : M)).target |
    ∃ H₀ : Matrix (Fin a) (Fin n) ℝ, H₀.rank = a ∧ ∃ D : Matrix (Fin v) (Fin v) ℝ,
      D.IsSymm ∧ (∀ i j, j ∉ s.val i → D i j = 0) ∧
      (H₀*(raw c z*Cw k))*D*(H₀*(raw c z*Cw k)).transpose = -(H₀*g c z.2*H₀.transpose)}
  have hE : Module.finrank ℝ E = n := by simpa using Module.finrank_eq_card_basis b
  have hnul (k : K) (c : atlas.centers) (s : Graph) : volume (bad k c s) = 0 := by
    have h := fixedMetricRaw_regular atlas coords f₀ hf b names e (c : M)
    have hbill := fixedMetricAllPlaneBill C n a hn ha han
    have hgraph := s.property
    apply fixedMetric_allRealPlanes_projection_null (Cw k) s.val _ (isOpen_extChartAt_target (I := I) (c : M))
      (g c) (hsym c) (hpos c) (hg c) (raw c) h.1 h.2
    omega
  have hnull := measure_iUnion_null fun k => measure_iUnion_null fun c => measure_iUnion_null (hnul k c)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with t ht
  intro k c x hx H₀ hH star hstar α Y D hD hsupport he
  apply ht
  refine mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨c,mem_iUnion.mpr ⟨⟨star,hstar⟩,(t,x),⟨⟨mem_univ _,hx⟩,
    H₀,hH,D,hD,hsupport,?_⟩,rfl⟩⟩⟩
  have hcol : raw c (t,x)*Cw k=realSparseMaterialColumns ord (weights k) α :=
    rawElementary_physicalColumns e ord (weights k) α
  exact (congrArg (fun P : Matrix (Fin n) (Fin v) ℝ => (H₀*P)*D*(H₀*P).transpose) hcol).trans he

end PhysicalElection

section IntegerReading

open CriticalEmbedding.Incidence Manifold
open scoped AtlasParameterInstances

variable {U L B Name J N E H M : Type*} [Fintype U] [Fintype L] [Fintype B] [Fintype Name] [Fintype J]
  [Fintype N] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] {n v d p a : ℕ}

/-- The old and both master arrays contributing to an integer character
belong to one countable library. Auxiliary real shifts do not enlarge
this index set. -/
def integralReadLibrary (axis : L ⊕ (L ⊕ U) ≃ Fin (n/20))
    (k : (CharacterLine n → Fin (n/20) → ℤ) × (Fin 2 → B × L → ℤ)) : CharacterNumbers n U L B :=
  packCharacterNumbers axis (fun i j => (k.1 i j : ℝ)) (fun m j => (k.2 m j : ℝ))

theorem actualIntegerRead_in_library {hn : 0 < n} {T : Fin 2 → Matrix Name B ℚ} {Nmin : Fin 2 → ℕ}
    (axis : L ⊕ (L ⊕ U) ≃ Fin (n/20)) (z : SparseIntegerCharacters n hn B L Name T Nmin) :
    integralReadLibrary axis (z.oldRows,z.elementary) = z.integerRead axis := rfl

/-- A single conull raw event holds simultaneously for every subsequently
elected integer character, even if its real shifts or other metadata
belong to an uncountable space. This statement uses the restored integer
numerators themselves, the actual common firsts and all real test planes. -/
theorem ae_allIntegerCharactersAffineMetric {hn₀ : 0 < n} {T : Fin 2 → Matrix Name B ℚ} {Nmin : Fin 2 → ℕ}
    (C : ℕ) (hn : max 600 (largeProjectedSparseRealBill (C+3)).choose ≤ n)
    (ha : n-2 ≤ a) (han : a ≤ n) (axis : L ⊕ (L ⊕ U) ≃ Fin (n/20))
    (e : Fin d ≃ RegisteredInputs L L U J) (ord : Fin v ≃ RegisteredNames (CharacterLine n) B B J)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
    (f₀ : N → M → ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ j)) (b : Module.Basis (Fin n) ℝ E)
    (names : RegisteredInputs L L U J ↪ N) (g : atlas.centers → E → Matrix (Fin n) (Fin n) ℝ)
    (hsym : ∀ c x, (g c x).IsSymm) (hg : ∀ c, ContDiffOn ℝ ∞ (g c) (extChartAt I (c : M)).target)
    (hpos : ∀ c : atlas.centers, ∀ x ∈ (extChartAt I (c : M)).target, (g c x).PosDef) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ z : SparseIntegerCharacters n hn₀ B L Name T Nmin,
      ∀ c : atlas.centers, ∀ x ∈ (extChartAt I (c : M)).target, ∀ H₀ : Matrix (Fin a) (Fin n) ℝ, H₀.rank = a →
      ∀ star : Fin v → Finset (Fin v), (∑ i, (star i).card) ≤ C*n*(Nat.sqrt n+1) →
        let α := affineRestrictedElementaryReadings atlas f₀ b names (Equiv.refl (Fin n)).toEmbedding
          (c : M) (coords t,x)
        let Y := H₀*realSparseMaterialColumns ord (z.integerRead axis) α
        ∀ D : Matrix (Fin v) (Fin v) ℝ, D.IsSymm → (∀ i j, j ∉ star i → D i j = 0) →
          Y*D*Y.transpose ≠ -(H₀*g c x*H₀.transpose) := by
  have hall := ae_fixedNumericalMetricLibrary C hn ha han (integralReadLibrary (B := B) axis)
    e ord atlas coords f₀ hf b names g hsym hg hpos
  filter_upwards [hall] with t ht
  intro z
  exact ht (z.oldRows,z.elementary)

end IntegerReading

end CriticalEmbedding.Coefficients
