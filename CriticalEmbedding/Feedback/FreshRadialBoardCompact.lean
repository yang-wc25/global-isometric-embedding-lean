import CriticalEmbedding.Feedback.FreshRadialBoard

noncomputable section
open Set Filter Metric Function Matrix CriticalEmbedding.Phase1
open scoped Classical ContDiff Topology Matrix ComplexOrder MatrixOrder
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.FreshTable
open CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open MvPolynomial CriticalEmbedding.NewBatch06 CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open GlobalEmbedding.Offline GlobalEmbedding.Paper
set_option maxHeartbeats 3150000
set_option synthInstance.maxSize 1800
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
local notation "V" => CriticalEmbedding.E n
local notation "Idx" => Fin n
local notation "Poly" => MvPolynomial (Fin n) ℂ
local notation "en" => EuclideanSpace.basisFun (Fin n) ℝ
open scoped Matrix.Norms.Elementwise
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
local notation "HN" => Matrix (Fin n) (Fin n) ℂ
local notation "Cols" => Fin n → MvPolynomial (Fin n) ℂ
local notation "Wide" => Fin n → Matrix κ (Fin n) ℂ
open Manifold IsManifold Bundle
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M]
variable {k : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] {Z₀ : Type*} [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Marks" => (HN × StrongDual ℝ V)
local notation "Arrays" => ((Fin n → Fin n → ℂ) × (Fin n → κ → Fin n → ℂ) × (Fin n → κ → Fin n → ℂ))
local notation "Seeds" => ((Fin n → κ → ℂ) × (Fin 2 → κ → ℂ) × (Fin n → ℂ) × (Fin n → Fin 2 → ℂ))

/-- A compact price domain for all angular/spatial observations of the
same normalized history. The finitely many operator coordinates may
occupy the entire paid ball; no grid or failure state is fixed here. -/
theorem Board.compact_rows (mark:Set Marks) (cm:IsCompact mark)
    (symm : ∀p∈mark,p.1.transpose=p.1)
    (posH : ∀p∈mark,(phaseImaginaryWeight p.1).PosDef)
    (K : Set Z) (ck : IsCompact K)
    (s : ℕ) (C₀ : ℝ) (cp : 0 ≤ C₀)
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
    ∃ E₀:Set (Board n κ s),IsCompact E₀ ∧ E₀ ⊆ Board.zone n κ s ∧
      (∀u∈E₀,(Board.raw u).transpose=Board.raw u ∧
        (phaseImaginaryWeight (Board.raw u)).PosDef) ∧
      ∀ {F : M → Y} {e : OpenPartialHomeomorph M V} {σ : ℝ}
        {N : NormalMeanChart S k F e σ} {o:V} {c:KernelAtlasChart N.row (N.row o).ker o}
        (T:OrdinaryRecursionMaterial N c Z₀) (basis:Module.Basis κ ℝ (N.row o).ker)
        {τ:Type*} [Fintype τ] [DecidableEq τ] (probe:Matrix τ κ ℂ) (cols:Matrix Idx τ ℂ)
        (p:Z₀) (hd:p∈T.domain) (b:ℝ),
      let W := T.coframe p hd
      let z := T.center p
      let B₀ := nativeRoot (T.hessian p)
      let material := (T.arrays basis p).inCoframe W B₀
      (T.hessian p,T.frequency p)∈mark →
      (∃ h ∈ K, whitenedHessian (T.hessian p) = H h ∧
        spatialEntries material.carrier (W z) = A h ∧
        (fun i => material.direction i (W z)) = V₀ h ∧
        OrdinaryRecursionMaterial.sectionAt T basis probe cols p = R h ∧
        T.left basis p = L h ∧ nativeRightColumn (T.rightMark p) = B h ∧
        T.projected basis p = U h) →
      b ∈ Icc (0:ℝ) 1 →
      ∀ (J:ℕ) (d:ℝ) (obs:V), material.Segment J s 1 (W z) obs d b C₀ →
      Board.point T basis probe cols s p W b ∈ E₀ := by
  let marks : Marks → ((Fin n → Fin n → ℂ) × StrongDual ℝ V) :=
    fun h => (fun i j => h.1 i j,h.2)
  have m : IsCompact (marks '' mark) := cm.image (by unfold marks;fun_prop)
  let encode : Z → Arrays × Seeds :=
    fun z => ((fun i j => H z i j,fun i a l => A z i a l,fun i a l => V₀ z i a l),
      (fun i a => R z i a,fun i a => L z i a,B z,fun i a => U z i a))
  have co : ContDiffOn ℝ ∞ encode K := by
    refine ContDiffOn.prodMk (ContDiffOn.prodMk ?_ (ContDiffOn.prodMk ?_ ?_))
      (ContDiffOn.prodMk ?_ (ContDiffOn.prodMk ?_ (ContDiffOn.prodMk ?_ ?_)))
    · exact contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr (hH i)
    · exact contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun a => contDiffOn_pi.mpr (hA i a)
    · exact contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun a => contDiffOn_pi.mpr (hV i a)
    · exact contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr (hR i)
    · exact contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr (hL i)
    · exact contDiffOn_pi.mpr hB
    · exact contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr (hU i)
  have c : IsCompact (encode '' K) := ck.image_of_continuousOn co.continuousOn
  let append : Arrays × Seeds → (Table n κ s × ℝ) → Arrays × Seeds × Table n κ s × ℝ :=
    fun q t => (q.1,q.2,t)
  let prices := (closedBall (0 : Table n κ s) C₀) ×ˢ Icc (0:ℝ) 1
  have pr : IsCompact prices := (isCompact_closedBall _ _).prod isCompact_Icc
  let E₀ : Set (Board n κ s) := (marks '' mark) ×ˢ
    ((fun q : (Arrays × Seeds) × (Table n κ s × ℝ) => append q.1 q.2) '' ((encode '' K) ×ˢ prices))
  have ce : IsCompact E₀ :=
    m.prod ((c.prod pr).image (by unfold append;fun_prop))
  refine ⟨E₀,ce,?_,?_,?_⟩
  · rintro ⟨h,rest⟩ ⟨_,⟨⟨x,t⟩,⟨⟨z,hz,rfl⟩,_⟩,rfl⟩⟩
    exact ⟨pos z hz,reserve z hz⟩
  · rintro ⟨h,rest⟩ ⟨⟨z,hz,rfl⟩,_⟩
    exact ⟨symm z hz,posH z hz⟩
  intro F e σ N o c₀ T basis τ _ _ probe cols p hd b W z B₀ material mk mem hb J d obs seg
  obtain ⟨h,hh,eqH,eqA,eqV,eqR,eqL,eqB,eqU⟩ := mem
  refine ⟨⟨_,mk,rfl⟩,⟨(encode h,pay s material (W z) b,b),⟨⟨h,hh,rfl⟩,?_,hb⟩,?_⟩⟩
  · simpa only [mem_closedBall,dist_zero_right] using pay_norm material (W z) obs d b C₀ hb.1 cp seg
  · change append (encode h) (pay s material (W z) b,b) =
      (((fun i j => whitenedHessian (T.hessian p) i j),
         (fun i a l => spatialEntries material.carrier (W z) i a l),
         (fun i a l => material.direction i (W z) a l)),
       ((fun i a => OrdinaryRecursionMaterial.sectionAt T basis probe cols p i a),
         (fun i a => T.left basis p i a),nativeRightColumn (T.rightMark p),
         (fun i a => T.projected basis p i a)),pay s material (W z) b,b)
    dsimp only [append,encode]
    rw [←eqH,←eqA,←eqV,←eqR,←eqL,←eqB,←eqU]

#print axioms Board.compact_rows
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.FreshTable
end
