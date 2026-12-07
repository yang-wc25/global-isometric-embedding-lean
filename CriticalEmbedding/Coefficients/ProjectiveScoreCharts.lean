import CriticalEmbedding.Coefficients.MaskedSpan
import CriticalEmbedding.Coefficients.QuadraticIncidence
import CriticalEmbedding.Coefficients.Continuation.RectangularSchurNormal
import CriticalEmbedding.Coefficients.Continuation.AffineGlobalJetFamily

/-! Smooth projective charts for the annihilator of the retained special
scores (TeX 1408–1434). Fix an invertible minor among the special rows and
enlarge their annihilator by keeping just those rows. Write their two blocks
as A and B. A normalized witness has free entries y with y_j=1 and pivot
entries -(A⁻¹ B)y. The normalization, chart domain and dimension are all
explicit. The independent ordinary-first exclusion is applied on these
moving charts. -/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Continuation Set Matrix MeasureTheory
open scoped ContDiff

variable {r d : ℕ}

abbrev FreeScoreDirection {d : ℕ} (j : Fin d) :=
  (LinearMap.proj j : (Fin d → ℝ) →ₗ[ℝ] ℝ).ker

def freeScoreVector (j : Fin d) (v : FreeScoreDirection j) : Fin d → ℝ :=
  Pi.single j 1 + v.val

theorem freeScoreVector_pivot (j : Fin d) (v : FreeScoreDirection j) :
    freeScoreVector j v j = 1 := by
  have h : v.val j = 0 := v.property
  simp [freeScoreVector, h]

theorem freeScoreDirection_finrank (j : Fin d) :
    Module.finrank ℝ (FreeScoreDirection j) + 1 = d := by
  let e : (Fin d → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj j
  have hsur : Function.Surjective e := fun y => ⟨fun _ => y,rfl⟩
  have hd := e.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsur, finrank_top, Module.finrank_fin_fun] at hd
  change Module.finrank ℝ e.ker + 1 = d
  have hone : Module.finrank ℝ ℝ = 1 := by simp
  omega

def scoreMinorChart (A : RectBlock r r) (B : RectBlock r d)
    (j : Fin d) (v : FreeScoreDirection j) : (Fin r → ℝ) × (Fin d → ℝ) :=
  ((-((Matrix.of A)⁻¹ * Matrix.of B)).mulVec (freeScoreVector j v), freeScoreVector j v)

theorem scoreMinorChart_ne_zero (A : RectBlock r r) (B : RectBlock r d)
    (j : Fin d) (v : FreeScoreDirection j) : scoreMinorChart A B j v ≠ 0 := by
  intro h
  have hj : freeScoreVector j v j = 0 := congrArg (fun z : (Fin r → ℝ) × (Fin d → ℝ) => z.2 j) h
  exact one_ne_zero ((freeScoreVector_pivot j v).symm.trans hj)

/-- The finite charts cover each nonzero witness to the retained pivot
equations, including when the entire special matrix has larger rank. -/
theorem exists_scoreMinorChart (A : RectBlock r r) (B : RectBlock r d)
    (hA : (Matrix.of A).det ≠ 0) (z : (Fin r → ℝ) × (Fin d → ℝ)) (hne : z ≠ 0)
    (hzero : (Matrix.of A).mulVec z.1 + (Matrix.of B).mulVec z.2 = 0) :
    ∃ (j : Fin d) (v : FreeScoreDirection j) (a : ℝ),
      a ≠ 0 ∧ scoreMinorChart A B j v = a • z := by
  classical
  have hu : (Matrix.of A).mulVec z.1 = -(Matrix.of B).mulVec z.2 := by
    calc
      _ = ((Matrix.of A).mulVec z.1 + (Matrix.of B).mulVec z.2) - (Matrix.of B).mulVec z.2 := by abel
      _ = _ := by rw [hzero, zero_sub]
  have hleft : z.1 = (-((Matrix.of A)⁻¹ * Matrix.of B)).mulVec z.2 := by
    have h := congrArg (fun x => ((Matrix.of A)⁻¹).mulVec x) hu
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA),
      Matrix.one_mulVec, Matrix.mulVec_neg, Matrix.neg_mulVec] using h
  obtain ⟨j, hj⟩ : ∃ j : Fin d, z.2 j ≠ 0 := by
    by_contra hall
    push_neg at hall
    have h2 : z.2 = 0 := funext hall
    exact hne (Prod.ext (by simpa [h2] using hleft) h2)
  let a := (z.2 j)⁻¹
  let v : FreeScoreDirection j :=
    ⟨a • z.2 - Pi.single j 1, by
      change a * z.2 j - (Pi.single j 1 : Fin d → ℝ) j = 0
      simp [a, hj]⟩
  have hfree : freeScoreVector j v = a • z.2 := by
    change (Pi.single j 1 : Fin d → ℝ) + (a • z.2 - Pi.single j 1) = a • z.2
    abel
  refine ⟨j, v, a, inv_ne_zero hj, Prod.ext ?_ hfree⟩
  change (-((Matrix.of A)⁻¹ * Matrix.of B)).mulVec (freeScoreVector j v) = a • z.1
  rw [hfree, Matrix.mulVec_smul, ← hleft]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The Schur normal map with lower blocks I and 0 gives precisely the
matrix mapping free entries into pivot entries, with its true minus sign.
This proves joint smoothness on the fixed invertible-minor domain. -/
theorem contDiffOn_scoreMinorChart (A : X → RectBlock r r) (B : X → RectBlock r d)
    (O : Set X) (hA : ContDiffOn ℝ ∞ A O) (hB : ContDiffOn ℝ ∞ B O)
    (hp : ∀ x ∈ O, (Matrix.of (A x)).det ≠ 0) (j : Fin d) :
    ContDiffOn ℝ ∞ (fun z : X × FreeScoreDirection j => scoreMinorChart (A z.1) (B z.1) j z.2)
      (O ×ˢ univ) := by
  let g (x : X) : RectPivotData r r d × RectBlock r d :=
    ((A x, B x, (1 : Matrix (Fin r) (Fin r) ℝ)), 0)
  have hg : ContDiffOn ℝ ∞ g O := (hA.prodMk (hB.prodMk contDiffOn_const)).prodMk contDiffOn_const
  let mat (x : X) : RectBlock r d := fun i l => (-((Matrix.of (A x))⁻¹ * Matrix.of (B x))) i l
  have hmat : ContDiffOn ℝ ∞ mat O := by
    apply ((contDiffOn_rectangularNormal r r d).comp hg (fun x hx => hp x hx)).congr
    intro x _
    funext i l
    change -(((Matrix.of (A x))⁻¹ * Matrix.of (B x)) i l) =
      (0 : ℝ) - ((1 : Matrix (Fin r) (Fin r) ℝ) * ((Matrix.of (A x))⁻¹ * Matrix.of (B x))) i l
    rw [Matrix.one_mul,zero_sub]
  let Y := X × FreeScoreDirection j
  let U : Set Y := O ×ˢ univ
  let y (z : Y) := freeScoreVector j z.2
  have hy : ContDiffOn ℝ ∞ y U :=
    contDiffOn_const.add ((FreeScoreDirection j).subtypeL.contDiff.comp contDiff_snd).contDiffOn
  apply ContDiffOn.prodMk _ hy
  apply contDiffOn_pi.mpr
  intro i
  change ContDiffOn ℝ ∞ (fun z : Y => ∑ l : Fin d,
    (-((Matrix.of (A z.1))⁻¹ * Matrix.of (B z.1))) i l * y z l) U
  apply ContDiffOn.sum
  intro l _
  have maps : MapsTo (@Prod.fst X (FreeScoreDirection j)) U O := fun _ hz => hz.1
  have cell := (contDiffOn_pi.mp (contDiffOn_pi.mp hmat i) l).comp contDiff_fst.contDiffOn maps
  exact cell.mul (contDiffOn_pi.mp hy l)

private theorem scoreLinear_smooth {S T : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup T] [NormedSpace ℝ T] (f : S →L[ℝ] T) : ContDiff ℝ ∞ (fun x => f x) := f.contDiff

private def packedScoreCLM {S T : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] [NormedAddCommGroup T] [NormedSpace ℝ T]
    (f : S → T) (ha : ∀ u v, f (u+v) = f u+f v) (hs : ∀ (c : ℝ) u, f (c • u) = c • f u) :
    S →L[ℝ] T :=
  ({ toFun := f, map_add' := ha, map_smul' := hs } : S →ₗ[ℝ] T).toContinuousLinearMap

private theorem packedScore_contDiff {S T : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] [NormedAddCommGroup T] [NormedSpace ℝ T]
    (f : S → T) (ha : ∀ u v, f (u+v) = f u+f v) (hs : ∀ (c : ℝ) u, f (c • u) = c • f u) :
    ContDiff ℝ ∞ f := (packedScoreCLM f ha hs).contDiff

private theorem packedScore_chain {S T R : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup R] [NormedSpace ℝ R]
    (f : S → T) (ha : ∀ u v, f (u+v) = f u+f v) (hs : ∀ (c : ℝ) u, f (c • u) = c • f u)
    (g : R → S) (x h : R) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y => f (g y)) x h = f (fderiv ℝ g x h) :=
  DFunLike.congr_fun (((packedScoreCLM f ha hs).hasFDerivAt.comp x hg.hasFDerivAt).fderiv) h

section OrdinaryElimination

variable [FiniteDimensional ℝ X] {E ι J : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [Fintype J]

/-- On any one open minor chart the full, unnormalized bad projection has
measure zero. The price of the witness in the host dimension is exactly
d-1, where d is the number of free coordinates. The ordinary firsts vary
in the original parameter, independently at each fixed material host.
The special table has already been elected and may vary smoothly in x. -/
theorem specialScoreMinor_ordinary_projection_null {p : ℕ}
    (basis : Module.Basis ι ℝ E)
    (pack : ((Fin r → ℝ) × (Fin d → ℝ)) →L[ℝ] OrdinaryBilinearForm E)
    (hinj : Function.Injective pack) (hsymm : ∀ v x y, pack v x y = pack v y x)
    (A : X → RectBlock r r) (B : X → RectBlock r d) (O : Set X) (hO : IsOpen O)
    (hA : ContDiffOn ℝ ∞ A O) (hB : ContDiffOn ℝ ∞ B O)
    (hp : ∀ x ∈ O, (Matrix.of (A x)).det ≠ 0)
    (jet : (Fin p → ℝ) × X → J → E)
    (hjet : ContDiffOn ℝ ∞ jet (univ ×ˢ O))
    (hsub : ∀ z : (Fin p → ℝ) × X, z.2 ∈ O →
      Function.Surjective (fderiv ℝ (fun a => jet (a, z.2)) z.1))
    (hdim : Module.finrank ℝ X + d ≤ Fintype.card J) :
    volume (Prod.fst '' {z : (Fin p → ℝ) × X | z.2 ∈ O ∧
      ∃ v : (Fin r → ℝ) × (Fin d → ℝ), v ≠ 0 ∧
        (Matrix.of (A z.2)).mulVec v.1 + (Matrix.of (B z.2)).mulVec v.2 = 0 ∧
        ∀ i : J, pack v (jet z i) (jet z i) = 0}) = 0 := by
  classical
  let Y (j : Fin d) := X × FreeScoreDirection j
  let O' (j : Fin d) : Set (Y j) := O ×ˢ univ
  let Q (j : Fin d) (y : Y j) := pack (scoreMinorChart (A y.1) (B y.1) j y.2)
  let jets (j : Fin d) (z : (Fin p → ℝ) × Y j) := jet (z.1, z.2.1)
  let R (j : Fin d) : Set ((Fin p → ℝ) × Y j) :=
    {z | z.2 ∈ O' j ∧ ∀ i : J, Q j z.2 (jets j z i) (jets j z i) = 0}
  have hnull (j : Fin d) : volume (Prod.fst '' R j) = 0 := by
    have hpck := packedScore_contDiff (S := (Fin r → ℝ) × (Fin d → ℝ)) (T := OrdinaryBilinearForm E)
      (fun v => pack v) pack.map_add (fun c v => pack.map_smul c v)
    have hQ := hpck.comp_contDiffOn (contDiffOn_scoreMinorChart A B O hA hB hp j)
    change ContDiffOn ℝ ∞ (Q j) (O' j) at hQ
    have hread : ContDiffOn ℝ ∞ (jets j) (univ ×ˢ O' j) := by
      let pull (z : (Fin p → ℝ) × Y j) : (Fin p → ℝ) × X := (z.1, z.2.1)
      have hreg : ContDiff ℝ ∞ pull := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
      exact hjet.comp hreg.contDiffOn (fun _ hz => ⟨mem_univ _, hz.2.1⟩)
    apply independentOrdinaryQuadrics_projection_null basis (Q j) (jets j) (O' j)
      (hO.prod isOpen_univ) hQ hread (R j)
    · intro z hz
      refine ⟨hz.1, ?_, hsymm _, hz.2⟩
      intro h
      exact scoreMinorChart_ne_zero _ _ j z.2.2 (hinj (h.trans (map_zero pack).symm))
    · intro z hz
      exact hsub (z.1, z.2.1) hz.1.1
    · change Module.finrank ℝ (X × FreeScoreDirection j) < Fintype.card J
      rw [Module.finrank_prod]
      have hfree := freeScoreDirection_finrank j
      omega
  apply measure_mono_null (t := ⋃ j : Fin d, Prod.fst '' R j) _ (measure_iUnion_null hnull)
  rintro _ ⟨z, ⟨hz, v, hv, hzero, hquad⟩, rfl⟩
  obtain ⟨j, w, a, _, heq⟩ := exists_scoreMinorChart (A z.2) (B z.2) (hp _ hz) v hv hzero
  apply mem_iUnion.mpr
  refine ⟨j, (z.1, (z.2, w)), ⟨⟨hz, mem_univ _⟩, ?_⟩, rfl⟩
  intro i
  change pack (scoreMinorChart (A z.2) (B z.2) j w) (jet z i) (jet z i) = 0
  rw [heq, map_smul]
  change a * pack v (jet z i) (jet z i) = 0
  rw [hquad i, mul_zero]

end OrdinaryElimination

section FixedSpecialVariations

/-- Smoothness as a function of the actual two matrix blocks and of the
free host coordinates. Its differential thus vanishes along any variation
fixing all three, irrespective of the ambient parameter dimension. -/
theorem differentiableAt_scoreMinorData (A : RectBlock r r) (B : RectBlock r d)
    (j : Fin d) (w : FreeScoreDirection j) (hp : (Matrix.of A).det ≠ 0) :
    DifferentiableAt ℝ
      (fun z : (RectBlock r r × RectBlock r d) × FreeScoreDirection j =>
        scoreMinorChart z.1.1 z.1.2 j z.2) ((A, B), w) := by
  let Z := RectBlock r r × RectBlock r d
  let O : Set Z := {z | (Matrix.of z.1).det ≠ 0}
  let ins (z : Z) : RectPivotData r r d × RectBlock r d :=
    ((z.1, z.2, (1 : Matrix (Fin r) (Fin r) ℝ)), 0)
  have hO : IsOpen O :=
    (isOpen_rectangularPivot r r d).preimage (show Continuous ins by dsimp [ins]; fun_prop)
  have hreg := contDiffOn_scoreMinorChart (Prod.fst : Z → RectBlock r r) Prod.snd O
    contDiff_fst.contDiffOn contDiff_snd.contDiffOn (fun _ h => h) j
  exact (hreg.contDiffAt ((hO.prod isOpen_univ).mem_nhds
    (show ((A, B), w) ∈ O ×ˢ univ from ⟨hp, mem_univ _⟩))).differentiableAt (by simp)

theorem fderiv_scoreMinorChart_fixed (A : X → RectBlock r r) (B : X → RectBlock r d)
    (j : Fin d) (w : X → FreeScoreDirection j) (x v : X) (hp : (Matrix.of (A x)).det ≠ 0)
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x)
    (hw : DifferentiableAt ℝ w x) (ha : fderiv ℝ A x v = 0)
    (hb : fderiv ℝ B x v = 0) (hv : fderiv ℝ w x v = 0) :
    fderiv ℝ (fun y => scoreMinorChart (A y) (B y) j (w y)) x v = 0 := by
  let g := fun z : (RectBlock r r × RectBlock r d) × FreeScoreDirection j =>
    scoreMinorChart z.1.1 z.1.2 j z.2
  have h := ((differentiableAt_scoreMinorData (A x) (B x) j (w x) hp).hasFDerivAt.comp x
    ((hA.hasFDerivAt.prodMk hB.hasFDerivAt).prodMk hw.hasFDerivAt)).fderiv
  calc
    _ = fderiv ℝ g ((A x, B x), w x) ((fderiv ℝ A x v, fderiv ℝ B x v), fderiv ℝ w x v) :=
      DFunLike.congr_fun h v
    _ = 0 := by rw [ha, hb, hv]; exact map_zero _

variable {N K J E : Type*} [Fintype N] [Fintype K] [Fintype J]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Keep the complete scalar jets on every named special input. -/
def specialJetReadout (names : K ⊕ J ↪ N) :
    (N → ℝ × E) →L[ℝ] (K → ℝ × E) :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (names (Sum.inl k))

/-- Ordinary rows read the first component of variation after the scalar
value. Nothing is frozen on the selected ordinary covector slots. -/
def ordinaryFirstReadout (names : K ⊕ J ↪ N) :
    (N → ℝ × E) →L[ℝ] (J → E) :=
  ContinuousLinearMap.pi fun i =>
    (ContinuousLinearMap.snd ℝ ℝ E).comp (ContinuousLinearMap.proj (names (Sum.inr i)))

/-- The same finite affine first-jet submersion permits every ordinary
first variation while fixing all values and firsts in the chosen special
family. Extra named inputs may be left entirely unchanged. -/
theorem selectOrdinaryFirsts_fix_special (names : K ⊕ J ↪ N) (jet : X → N → ℝ × E)
    (x : X) (hjet : DifferentiableAt ℝ jet x) (hsub : Function.Surjective (fderiv ℝ jet x))
    (u : J → E) :
    ∃ v : X, fderiv ℝ (fun y => specialJetReadout names (jet y)) x v = 0 ∧
      fderiv ℝ (fun y => ordinaryFirstReadout names (jet y)) x v = u := by
  classical
  let data : K ⊕ J → ℝ × E := Sum.elim (fun _ => 0) (fun i => (0, u i))
  let perturb := Function.extend names data (fun _ => 0)
  have hat (i : K ⊕ J) : perturb (names i) = data i :=
    names.injective.extend_apply data _ i
  obtain ⟨v, hv⟩ := hsub perturb
  have hs := ((specialJetReadout names (E := E)).hasFDerivAt.comp x hjet.hasFDerivAt).fderiv
  have ho := ((ordinaryFirstReadout names (E := E)).hasFDerivAt.comp x hjet.hasFDerivAt).fderiv
  refine ⟨v, ?_, ?_⟩
  · calc
      _ = specialJetReadout names (fderiv ℝ jet x v) := DFunLike.congr_fun hs v
      _ = 0 := by rw [hv]; exact funext fun k => hat (Sum.inl k)
  · calc
      _ = ordinaryFirstReadout names (fderiv ℝ jet x v) := DFunLike.congr_fun ho v
      _ = u := by rw [hv]; exact funext fun i => congrArg Prod.snd (hat (Sum.inr i))

end FixedSpecialVariations

section ActualAtlas

open Manifold CriticalEmbedding.Incidence
open scoped AtlasParameterInstances

variable {E H M N K J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [Fintype N] [Fintype K] [Fintype J]

/-- The disjoint-slot lift holds for the actual fixed finite atlas spray on
the manifold, around every original base tuple, in every material chart. -/
theorem affineAtlasOrdinaryFirsts_fix_special (A : FiniteJetAtlas I M) (f₀ : N → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ i)) (names : K ⊕ J ↪ N)
    (c x : M) (hx : x ∈ (extChartAt I c).source) (p : FiniteJetParameters A N)
    (u : J → E →L[ℝ] ℝ) :
    let e := extChartAt I c
    let jets := fun q : FiniteJetParameters A N => affineGlobalChartJets A f₀ e.symm (q, e x)
    ∃ v : FiniteJetParameters A N,
      fderiv ℝ (fun q => specialJetReadout names (jets q)) p v = 0 ∧
      fderiv ℝ (fun q => ordinaryFirstReadout names (jets q)) p v = u := by
  let e := extChartAt I c
  let joint := affineGlobalChartJets A f₀ e.symm
  have ho := isOpen_extChartAt_target (I := I) c
  have hreg := contDiffOn_affineGlobalChartJets A f₀ hf e.symm e.target ho (contMDiffOn_extChartAt_symm c)
  have hjoint : DifferentiableAt ℝ joint (p, e x) :=
    (hreg.contDiffAt ((isOpen_univ.prod ho).mem_nhds
      (show (p, e x) ∈ univ ×ˢ e.target from ⟨mem_univ _, e.map_source hx⟩))).differentiableAt (by simp)
  have hins : DifferentiableAt ℝ (fun q : FiniteJetParameters A N => (q,e x)) p :=
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) p (e x)).differentiableAt
  have hs := hjoint.comp p hins
  exact selectOrdinaryFirsts_fix_special names _ p hs
    (surjective_fderiv_affineGlobalChartJets A f₀ hf c x hx p) u

end ActualAtlas

section MovingSpecialElimination

variable {P Y Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private theorem score_fderiv_slice (f : P × Y → Z) (p : P) (y : Y)
    (hf : DifferentiableAt ℝ f (p, y)) (v : P) :
    fderiv ℝ (fun q => f (q, y)) p v = fderiv ℝ f (p, y) (v, 0) :=
  DFunLike.congr_fun (hf.hasFDerivAt.comp p (hasFDerivAt_prodMk_left (𝕜 := ℝ) p y)).fderiv v

variable [FiniteDimensional ℝ X] {E ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ι] [Fintype J]

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual bad parameter projection on an arbitrary moving minor domain.
The special blocks and the independent ordinary firsts vary in the SAME
parameter. Only directions keeping the two special blocks fixed are used.
Neither their values nor the original parameters are counted as witness
dimensions. -/
theorem movingSpecialScoreMinor_projection_null {p : ℕ}
    (basis : Module.Basis ι ℝ E)
    (pack : ((Fin r → ℝ) × (Fin d → ℝ)) →L[ℝ] OrdinaryBilinearForm E)
    (hinj : Function.Injective pack) (hsymm : ∀ v x y, pack v x y = pack v y x)
    (A : (Fin p → ℝ) × X → RectBlock r r) (B : (Fin p → ℝ) × X → RectBlock r d)
    (jet : (Fin p → ℝ) × X → J → E)
    (U : Set ((Fin p → ℝ) × X)) (hU : IsOpen U)
    (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U) (hjet : ContDiffOn ℝ ∞ jet U)
    (hp : ∀ z ∈ U, (Matrix.of (A z)).det ≠ 0)
    (hlift : ∀ z ∈ U, ∀ u : J → E, ∃ v : Fin p → ℝ,
      fderiv ℝ (fun q => A (q, z.2)) z.1 v = 0 ∧ fderiv ℝ (fun q => B (q, z.2)) z.1 v = 0 ∧
      fderiv ℝ (fun q => jet (q, z.2)) z.1 v = u)
    (hdim : Module.finrank ℝ X + d ≤ Fintype.card J) :
    volume (Prod.fst '' {z : (Fin p → ℝ) × X | z ∈ U ∧
      ∃ v : (Fin r → ℝ) × (Fin d → ℝ), v ≠ 0 ∧
        (Matrix.of (A z)).mulVec v.1 + (Matrix.of (B z)).mulVec v.2 = 0 ∧
        ∀ i : J, pack v (jet z i) (jet z i) = 0}) = 0 := by
  classical
  let Host (j : Fin d) := X × FreeScoreDirection j
  let Mark (j : Fin d) := (Fin p → ℝ) × Host j
  let foot (j : Fin d) (z : Mark j) : (Fin p → ℝ) × X := (z.1, z.2.1)
  let Ω (j : Fin d) := foot j ⁻¹' U
  let G (j : Fin d) (z : Mark j) := scoreMinorChart (A (foot j z)) (B (foot j z)) j z.2.2
  let Q (j : Fin d) (z : Mark j) := pack (G j z)
  let jets (j : Fin d) (z : Mark j) := jet (foot j z)
  let R (j : Fin d) : Set (Mark j) :=
    {z | z ∈ Ω j ∧ ∀ i : J, Q j z (jets j z i) (jets j z i) = 0}
  have hnull (j : Fin d) : volume (Prod.fst '' R j) = 0 := by
    have hfoot : ContDiff ℝ ∞ (foot j) := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
    have hΩ : IsOpen (Ω j) := hU.preimage hfoot.continuous
    let assoc (z : Mark j) := (foot j z, z.2.2)
    have hassoc : ContDiff ℝ ∞ assoc := hfoot.prodMk (contDiff_snd.comp contDiff_snd)
    have hmap : MapsTo assoc (Ω j) (U ×ˢ univ) := fun _ hz => ⟨hz,mem_univ _⟩
    have hchart := contDiffOn_scoreMinorChart A B U hA hB hp j
    have hG := hchart.comp hassoc.contDiffOn hmap
    change ContDiffOn ℝ ∞ (G j) (Ω j) at hG
    have hpck := packedScore_contDiff (S := (Fin r → ℝ) × (Fin d → ℝ)) (T := OrdinaryBilinearForm E)
      (fun v => pack v) pack.map_add (fun c v => pack.map_smul c v)
    have hQ := hpck.comp_contDiffOn hG
    change ContDiffOn ℝ ∞ (Q j) (Ω j) at hQ
    have hjs : ContDiffOn ℝ ∞ (jets j) (Ω j) := hjet.comp hfoot.contDiffOn (fun _ hz => hz)
    apply independentOrdinaryQuadrics_projection_null_of_fixed_form_lifts basis (Q j) (jets j)
      (Ω j) hΩ hQ hjs (R j)
    · intro z hz
      refine ⟨hz.1, ?_, hsymm _, hz.2⟩
      intro h
      exact scoreMinorChart_ne_zero _ _ j z.2.2 (hinj (h.trans (map_zero pack).symm))
    · intro z hz u
      obtain ⟨v, hva, hvb, hfirst⟩ := hlift (foot j z) hz.1 u
      have hGd := (hG.contDiffAt (hΩ.mem_nhds hz.1)).differentiableAt (by simp)
      have hQd := (hQ.contDiffAt (hΩ.mem_nhds hz.1)).differentiableAt (by simp)
      have hjd := (hjs.contDiffAt (hΩ.mem_nhds hz.1)).differentiableAt (by simp)
      have hbase := hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2.1
      have hslice := hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2
      have hAs := ((hA.contDiffAt (hU.mem_nhds hz.1)).differentiableAt (by simp)).comp z.1
        hbase.differentiableAt
      have hBs := ((hB.contDiffAt (hU.mem_nhds hz.1)).differentiableAt (by simp)).comp z.1
        hbase.differentiableAt
      have hzG : fderiv ℝ (fun t => G j (t, z.2)) z.1 v = 0 :=
        fderiv_scoreMinorChart_fixed (fun t => A (t, z.2.1)) (fun t => B (t, z.2.1))
          j (fun _ => z.2.2) z.1 v (hp _ hz.1) hAs hBs (differentiableAt_const z.2.2) hva hvb (by simp)
      have hgs := hGd.comp z.1 hslice.differentiableAt
      have hder := packedScore_chain (S := (Fin r → ℝ) × (Fin d → ℝ)) (T := OrdinaryBilinearForm E)
        (fun y => pack y) pack.map_add (fun c u => pack.map_smul c u) (fun t => G j (t,z.2)) z.1 v hgs
      refine ⟨v, ?_, ?_⟩
      · calc
          _ = fderiv ℝ (fun t => Q j (t, z.2)) z.1 v :=
            (score_fderiv_slice (Q j) z.1 z.2 hQd v).symm
          _ = pack (fderiv ℝ (fun t => G j (t, z.2)) z.1 v) := hder
          _ = 0 := by rw [hzG, map_zero]
      · exact (score_fderiv_slice (jets j) z.1 z.2 hjd v).symm.trans hfirst
    · change Module.finrank ℝ (X × FreeScoreDirection j) < Fintype.card J
      rw [Module.finrank_prod]
      have hfree := freeScoreDirection_finrank j
      omega
  apply measure_mono_null (t := ⋃ j : Fin d, Prod.fst '' R j) _ (measure_iUnion_null hnull)
  rintro _ ⟨z, ⟨hz, v, hv, hzero, hquad⟩, rfl⟩
  obtain ⟨j, w, a, _, heq⟩ := exists_scoreMinorChart (A z) (B z) (hp z hz) v hv hzero
  apply mem_iUnion.mpr
  refine ⟨j, (z.1, (z.2, w)), ⟨hz, ?_⟩, rfl⟩
  intro i
  change pack (scoreMinorChart (A z) (B z) j w) (jet z i) (jet z i) = 0
  rw [heq, map_smul]
  change a * pack v (jet z i) (jet z i) = 0
  rw [hquad i, mul_zero]

end MovingSpecialElimination

section NamedRawElection

variable [FiniteDimensional ℝ X] {E ι N K J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ι] [Fintype N] [Fintype K] [Fintype J]

/-- The full bad projection for the common named jet tuple. Both retained
special blocks are computed from the values and firsts of their actual
source slots. The ordinary scores use the other designated firsts of that
same tuple. A submersion of the entire finite affine jet family suffices. -/
theorem namedJetSpecialScore_projection_null {p : ℕ}
    (basis : Module.Basis ι ℝ E) (names : K ⊕ J ↪ N)
    (pack : ((Fin r → ℝ) × (Fin d → ℝ)) →L[ℝ] OrdinaryBilinearForm E)
    (hinj : Function.Injective pack) (hsymm : ∀ v x y, pack v x y = pack v y x)
    (raw : (Fin p → ℝ) × X → N → ℝ × E)
    (A : X × (K → ℝ × E) → RectBlock r r) (B : X × (K → ℝ × E) → RectBlock r d)
    (U : Set ((Fin p → ℝ) × X)) (hU : IsOpen U) (hraw : ContDiffOn ℝ ∞ raw U)
    (O : Set (X × (K → ℝ × E))) (hO : IsOpen O)
    (hA : ContDiffOn ℝ ∞ A O) (hB : ContDiffOn ℝ ∞ B O)
    (hmap : ∀ z ∈ U, (z.2, specialJetReadout names (raw z)) ∈ O)
    (hp : ∀ z ∈ U, (Matrix.of (A (z.2, specialJetReadout names (raw z)))).det ≠ 0)
    (hsub : ∀ z ∈ U, Function.Surjective (fderiv ℝ (fun q => raw (q, z.2)) z.1))
    (hdim : Module.finrank ℝ X + d ≤ Fintype.card J) :
    let input := fun z : (Fin p → ℝ) × X => (z.2, specialJetReadout names (raw z))
    let jet := fun z => ordinaryFirstReadout names (raw z)
    volume (Prod.fst '' {z : (Fin p → ℝ) × X | z ∈ U ∧
      ∃ v : (Fin r → ℝ) × (Fin d → ℝ), v ≠ 0 ∧
        (Matrix.of (A (input z))).mulVec v.1 + (Matrix.of (B (input z))).mulVec v.2 = 0 ∧
        ∀ i : J, pack v (jet z i) (jet z i) = 0}) = 0 := by
  let input := fun z : (Fin p → ℝ) × X => (z.2, specialJetReadout names (raw z))
  let first := fun z => ordinaryFirstReadout names (raw z)
  have hinput : ContDiffOn ℝ ∞ input U := contDiff_snd.contDiffOn.prodMk
    ((scoreLinear_smooth (S := N → ℝ × E) (T := K → ℝ × E) (specialJetReadout names)).comp_contDiffOn hraw)
  have hfirst : ContDiffOn ℝ ∞ first U := (scoreLinear_smooth (S := N → ℝ × E) (T := J → E) (ordinaryFirstReadout names)).comp_contDiffOn hraw
  apply movingSpecialScoreMinor_projection_null basis pack hinj hsymm
    (A ∘ input) (B ∘ input) first U hU (hA.comp hinput hmap) (hB.comp hinput hmap) hfirst hp _ hdim
  intro z hz u
  have hslice := hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2
  have hrawD := ((hraw.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).comp z.1
    hslice.differentiableAt
  obtain ⟨v, hspecial, hordinary⟩ := selectOrdinaryFirsts_fix_special names
    (fun q => raw (q, z.2)) z.1 hrawD (hsub z hz) u
  have hspecD := (specialJetReadout (E := E) names).differentiableAt.comp z.1 hrawD
  have hconst : HasFDerivAt (fun _ : Fin p → ℝ => z.2) (0 : (Fin p → ℝ) →L[ℝ] X) z.1 :=
    hasFDerivAt_const z.2 z.1
  have hinner := hconst.prodMk hspecD.hasFDerivAt
  have hzero : fderiv ℝ (fun q => input (q, z.2)) z.1 v = 0 := by
    calc
      _ = ((0 : X), fderiv ℝ (fun q => specialJetReadout names (raw (q, z.2))) z.1 v) :=
        DFunLike.congr_fun hinner.fderiv v
      _ = 0 := by rw [hspecial]; rfl
  have hD : DifferentiableAt ℝ (fun q => input (q, z.2)) z.1 := hinner.differentiableAt
  have chain {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      (T : X × (K → ℝ × E) → Z) (hT : ContDiffOn ℝ ∞ T O) :
      fderiv ℝ (fun q => T (input (q, z.2))) z.1 v = 0 := by
    have hd := (hT.contDiffAt (hO.mem_nhds (hmap z hz))).differentiableAt (by simp)
    calc
      _ = fderiv ℝ T (input z) (fderiv ℝ (fun q => input (q, z.2)) z.1 v) :=
        DFunLike.congr_fun (hd.hasFDerivAt.comp z.1 hD.hasFDerivAt).fderiv v
      _ = 0 := by rw [hzero, map_zero]
  exact ⟨v, chain A hA, chain B hB, hordinary⟩

end NamedRawElection

end CriticalEmbedding.Coefficients
