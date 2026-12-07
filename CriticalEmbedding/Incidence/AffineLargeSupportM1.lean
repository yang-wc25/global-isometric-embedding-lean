import CriticalEmbedding.Incidence.LargeSupportM1
import CriticalEmbedding.Coefficients.Continuation.AffineJetElection
import CriticalEmbedding.Coefficients.JointFirstRank

/-!
# Large-support tests on the actual common affine scalar family

Names of the retained `2n` independent firsts are embedded in one fixed
raw scalar inventory. Values of *all* scalar fields and the remaining
firsts belong to the ancillary coordinates, so the same tangent direction
keeps the entire remainder fixed. Every support chart uses the same raw
parameter space and the same affine material perturbation.
-/

noncomputable section

namespace CriticalEmbedding.Incidence.LargeSupport

open Set Manifold MeasureTheory CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open scoped Classical ContDiff Topology BigOperators AtlasParameterInstances

variable {E N J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [Fintype N] [Fintype J] {n p : ℕ}

abbrev ScalarJets (N E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := N → ℝ × (E →L[ℝ] ℝ)

/-- All scalar values, and exactly the firsts outside the chosen names. -/
abbrev Companion (names : J ↪ N) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (N → ℝ) × ({i : N // i ∉ Set.range names} → E →L[ℝ] ℝ)

def companionRead (names : J ↪ N) : ScalarJets N E →L[ℝ] Companion names E :=
  (ContinuousLinearMap.pi fun i => (ContinuousLinearMap.fst ℝ ℝ (E →L[ℝ] ℝ)).comp (ContinuousLinearMap.proj i)).prod
    (ContinuousLinearMap.pi fun i => (ContinuousLinearMap.snd ℝ ℝ (E →L[ℝ] ℝ)).comp (ContinuousLinearMap.proj i.val))

/-- Actual firsts of the selected names on the material basis. -/
def ordinaryRead (b : Module.Basis (Fin n) ℝ E) (names : J ↪ N) : ScalarJets N E →L[ℝ] Jet J n :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.pi fun i =>
    (ContinuousLinearMap.apply ℝ ℝ (b i)).comp
      ((ContinuousLinearMap.snd ℝ ℝ (E →L[ℝ] ℝ)).comp (ContinuousLinearMap.proj (names j)))

/-- For a prescribed simultaneous variation of the ordinary true firsts,
the direction in the fixed raw jet space has zero scalar values everywhere
and zero firsts on the entire complementary inventory. -/
theorem exists_companion_fixed_jet (b : Module.Basis (Fin n) ℝ E) (names : J ↪ N) (v : Jet J n) :
    ∃ h : ScalarJets N E, companionRead names h = 0 ∧ ordinaryRead b names h = v := by
  classical
  let cov := fun j => (b.constr ℝ (v j)).toContinuousLinearMap
  let all := Function.extend names cov (fun _ : N => (0 : E →L[ℝ] ℝ))
  let h : ScalarJets N E := fun i => (0,all i)
  refine ⟨h,?_,?_⟩
  · apply Prod.ext
    · rfl
    · funext i
      calc
        (companionRead names h).2 i = all i.val := rfl
        _ = (0 : E →L[ℝ] ℝ) := Function.extend_apply' cov (fun _ : N => (0 : E →L[ℝ] ℝ)) i.val i.property
        _ = (0 : Companion names E).2 i := rfl
  · funext j i
    change all (names j) (b i) = v j i
    have he : all (names j) = cov j := names.injective.extend_apply cov _ j
    rw [he]
    exact b.constr_basis ℝ (v j) i

section Local

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- The support-chart M1 equation on the complete raw jet, with the material
mark and projective/nuisance variables kept in `X`. -/
def chartEquation (b : Module.Basis (Fin n) ℝ E) (names : J ↪ N) (w : X → J → ℝ)
    (rest : X × Companion names E → SymmetricPivotCoordinates n) (s : X × ScalarJets N E) : SymmetricPivotCoordinates n :=
  rest (s.1,companionRead names s.2) + ordinarySquares (w s.1) (ordinaryRead b names s.2)

private theorem chartEquation_smooth (b : Module.Basis (Fin n) ℝ E) (names : J ↪ N) (w : X → J → ℝ)
    (rest : X × Companion names E → SymmetricPivotCoordinates n) (O : Set X) (hw : ContDiffOn ℝ ∞ w O)
    (hr : ContDiffOn ℝ ∞ rest (O ×ˢ univ)) : ContDiffOn ℝ ∞ (chartEquation b names w rest) (O ×ˢ univ) := by
  have hc := (companionRead (E := E) names).contDiff.comp
    (contDiff_snd : ContDiff ℝ ∞ (@Prod.snd X (ScalarJets N E)))
  have hs := (ordinaryRead b names).contDiff.comp (contDiff_snd : ContDiff ℝ ∞ (@Prod.snd X (ScalarJets N E)))
  have ha : ContDiffOn ℝ ∞ (fun s : X × ScalarJets N E => rest (s.1,companionRead names s.2)) (O ×ˢ univ) :=
    hr.comp (contDiff_fst.contDiffOn.prodMk hc.contDiffOn) (fun _ hz => ⟨hz.1,mem_univ _⟩)
  have hw' : ContDiffOn ℝ ∞ (fun s : X × ScalarJets N E => w s.1) (O ×ˢ univ) :=
    hw.comp contDiff_fst.contDiffOn (fun _ hz => hz.1)
  exact ha.add (contDiff_joint_squares.comp_contDiffOn (hw'.prodMk hs.contDiffOn))

/-- The actual vertical normal rank at a marked full jet. It is obtained
from the companion-preserving raw first variations, without assuming a
rank bound on the composite defining equation. -/
theorem vertical_chartEquation_surjective (b : Module.Basis (Fin n) ℝ E) (names : J ↪ N) (w : X → J → ℝ)
    (rest : X × Companion names E → SymmetricPivotCoordinates n) (x : X) (f : ScalarJets N E)
    (hr : DifferentiableAt ℝ rest (x,companionRead names f))
    (he : DifferentiableAt ℝ (chartEquation b names w rest) (x,f))
    (hnz : ∀ j, w x j ≠ 0) (hspan : Submodule.span ℝ (Set.range (ordinaryRead b names f)) = ⊤) :
    Function.Surjective ((fderiv ℝ (chartEquation b names w rest) (x,f)).toLinearMap.comp
      (LinearMap.inr ℝ X (ScalarJets N E))) := by
  let C := companionRead (E := E) names
  let F := ordinaryRead b names
  let insert := ContinuousLinearMap.inr ℝ X (ScalarJets N E)
  let cdir := (0 : ScalarJets N E →L[ℝ] X).prod C
  have hcdir : HasFDerivAt (fun z : ScalarJets N E => (x,C z)) cdir f :=
    (hasFDerivAt_const x f).prodMk C.hasFDerivAt
  have hfixed := (he.hasFDerivAt.comp f (hasFDerivAt_prodMk_right (𝕜 := ℝ) x f)).fderiv
  have htotal := ((hr.hasFDerivAt.comp f hcdir).add
    ((hasFDerivAt_ordinarySquares (w x) (F f)).comp f F.hasFDerivAt)).fderiv
  have hchain : (fderiv ℝ (chartEquation b names w rest) (x,f)).comp insert =
      (fderiv ℝ rest (x,C f)).comp cdir + (ordinaryDerivative (w x) (F f)).comp F := hfixed.symm.trans htotal
  intro target
  obtain ⟨v,hv⟩ := ordinaryDerivative_surjective (w x) (F f) hnz hspan target
  obtain ⟨lift,hc,hf⟩ := exists_companion_fixed_jet b names v
  refine ⟨lift,?_⟩
  have hh := DFunLike.congr_fun hchain lift
  change fderiv ℝ (chartEquation b names w rest) (x,f) (0,lift) =
    fderiv ℝ rest (x,C f) (0,C lift) + ordinaryDerivative (w x) (F f) (F lift) at hh
  change C lift = 0 at hc
  change F lift = v at hf
  rw [hc,hf,hv] at hh
  have hz : (0,(0 : Companion names E)) = (0 : X × Companion names E) := rfl
  rw [hz,map_zero,zero_add] at hh
  rw [LinearMap.comp_apply,LinearMap.inr_apply]
  exact hh

/-- A normal chart for any fixed support and actual marked scalar-jet
readout. It contains no independent transversality or lifting premise. -/
def normalChart (field : (Fin p → ℝ) × X → ScalarJets N E) (b : Module.Basis (Fin n) ℝ E)
    (names : J ↪ N) (w : X → J → ℝ) (rest : X × Companion names E → SymmetricPivotCoordinates n)
    (O : Set X) (hO : IsOpen O) (hw : ContDiffOn ℝ ∞ w O) (hr : ContDiffOn ℝ ∞ rest (O ×ˢ univ))
    (R : Set ((Fin p → ℝ) × X)) (relevant : ∀ z ∈ R, z.2 ∈ O ∧
      chartEquation b names w rest (z.2,field z) = 0 ∧ (∀ j, w z.2 j ≠ 0) ∧
      Submodule.span ℝ (Set.range (ordinaryRead b names (field z))) = ⊤)
    (hdim : Module.finrank ℝ X < (n+1).choose 2) :
    NormalJetChart p X X (ScalarJets N E) (SymmetricPivotCoordinates n) field := by
  let eqn := chartEquation b names w rest
  let T := fun z : (Fin p → ℝ) × X => (fderiv ℝ eqn (z.2,field z)).ker
  have hreg := chartEquation_smooth b names w rest O hw hr
  exact {
    host := O, hostOpen := hO, ancillary := id, ancillarySmooth := contDiff_id.contDiffOn
    window := O ×ˢ univ, windowOpen := hO.prod isOpen_univ, equation := eqn, equationSmooth := hreg
    incidence := R, tangent := T, tangent_eq := fun _ _ => rfl, codim := (n+1).choose 2, hostDim := hdim
    relevant := fun z hz => ⟨(relevant z hz).1, ⟨(relevant z hz).1,mem_univ _⟩, (relevant z hz).2.1⟩
    verticalCodim := by
      intro z hz
      obtain ⟨hzo,_,hnz,hspan⟩ := relevant z hz
      have hdR := (hr.contDiffAt ((hO.prod isOpen_univ).mem_nhds
        (show (z.2,companionRead names (field z)) ∈ O ×ˢ univ from ⟨hzo,mem_univ _⟩))).differentiableAt (by simp)
      have hdE := (hreg.contDiffAt ((hO.prod isOpen_univ).mem_nhds
        (show (z.2,field z) ∈ O ×ˢ univ from ⟨hzo,mem_univ _⟩))).differentiableAt (by simp)
      let D := (fderiv ℝ eqn (z.2,field z)).toLinearMap.comp (LinearMap.inr ℝ X (ScalarJets N E))
      have hsur : Function.Surjective D := vertical_chartEquation_surjective b names w rest z.2 (field z) hdR hdE hnz hspan
      have hnull := D.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr hsur,finrank_top,symmetricPivotCoordinates_finrank] at hnull
      exact hnull.le }

end Local

section Assembly

variable {q k m : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Install the selected actual firsts in their named rows and read the
remaining rows from the current material ancillary coordinates. -/
def assembledFirst (selected : Finset (Fin q)) (b : Module.Basis (Fin n) ℝ E) (names : selected ↪ N)
    (other : X × Companion names E → {i : Fin q // i ∉ selected} → Fin n → ℝ)
    (z : X × ScalarJets N E) (i : Fin q) : Fin n → ℝ :=
  if hi : i ∈ selected then ordinaryRead b names z.2 ⟨i,hi⟩
  else other (z.1,companionRead names z.2) ⟨i,hi⟩

/-- The signed squares of the other true rows and both measured public
Hessian combinations, in the same ordered material coordinates. -/
def assembledRemainder (selected : Finset (Fin q)) (names : selected ↪ N)
    (D t : X → Fin q → ℝ) (v : X → Fin 2 → Fin m → ℝ) (C : Matrix (Fin k) (Fin m) ℝ)
    (other : X × Companion names E → {i : Fin q // i ∉ selected} → Fin n → ℝ)
    (H : X × Companion names E → Fin 2 → Fin k → Fin n → Fin n → ℝ)
    (z : X × Companion names E) : SymmetricPivotCoordinates n :=
  orderedEntries ((∑ i : {i : Fin q // i ∉ selected}, (D z.1 i.val * t z.1 i.val) •
    Funded.covectorSquare (other z i)) + ∑ a, combination (H z a) (C.mulVec (v z.1 a)))

theorem assembled_eq_whole (selected : Finset (Fin q)) (b : Module.Basis (Fin n) ℝ E) (names : selected ↪ N)
    (D t : X → Fin q → ℝ) (v : X → Fin 2 → Fin m → ℝ) (C : Matrix (Fin k) (Fin m) ℝ)
    (other : X × Companion names E → {i : Fin q // i ∉ selected} → Fin n → ℝ)
    (H : X × Companion names E → Fin 2 → Fin k → Fin n → Fin n → ℝ) (z : X × ScalarJets N E) :
    chartEquation b names (fun x j => D x j.val*t x j.val)
      (assembledRemainder selected names D t v C other H) z =
    orderedEntries (materialM1 (assembledFirst selected b names other z) (H (z.1,companionRead names z.2))
      C (D z.1) (t z.1) (v z.1)) := by
  classical
  let g := assembledFirst selected b names other z
  let u := (z.1,companionRead names z.2)
  let w := fun i => D z.1 i * t z.1 i
  have ho (j : {i : Fin q // i ∉ selected}) : g j.val = other u j := by simp [g,assembledFirst,j.property,u]
  have hs (j : selected) : g j.val = ordinaryRead b names z.2 j := by simp [g,assembledFirst,j.property]
  have hs' : (fun j : selected => g j.val) = ordinaryRead b names z.2 := funext hs
  have h := exact_split selected w g (H u) C (v z.1)
  rw [hs'] at h
  change _ = orderedEntries (combination (fun i => Funded.covectorSquare (g i)) w +
    ∑ a, combination (H u a) (C.mulVec (v z.1 a)))
  rw [h]
  change assembledRemainder selected names D t v C other H u + _ = complementReadout selected w g (H u) C (v z.1) + _
  congr 1
  simp only [assembledRemainder,complementReadout,ho,u,w]

private theorem orderedEntries_smooth {W : Set X} {f : X → Matrix (Fin n) (Fin n) ℝ}
    (hf : ∀ i j, ContDiffOn ℝ ∞ (fun x => f x i j) W) :
    ContDiffOn ℝ ∞ (fun x => orderedEntries (f x)) W :=
  contDiffOn_pi.mpr fun _ => hf _ _

/-- Smoothness of the literal remainder needs only smoothness of its
scalar material inputs. The complement may have arbitrary dependence on all
scalar values and on the nonselected first derivatives. -/
theorem assembledRemainder_smooth (selected : Finset (Fin q)) (names : selected ↪ N)
    (D t : X → Fin q → ℝ) (v : X → Fin 2 → Fin m → ℝ) (C : Matrix (Fin k) (Fin m) ℝ)
    (other : X × Companion names E → {i : Fin q // i ∉ selected} → Fin n → ℝ)
    (H : X × Companion names E → Fin 2 → Fin k → Fin n → Fin n → ℝ)
    (O : Set X) (hD : ContDiffOn ℝ ∞ D O) (ht : ContDiffOn ℝ ∞ t O) (hv : ContDiffOn ℝ ∞ v O)
    (ho : ContDiffOn ℝ ∞ other (O ×ˢ univ)) (hH : ContDiffOn ℝ ∞ H (O ×ˢ univ)) :
    ContDiffOn ℝ ∞ (assembledRemainder selected names D t v C other H) (O ×ˢ univ) := by
  let W := O ×ˢ (univ : Set (Companion names E))
  have fstMap : MapsTo (@Prod.fst X (Companion names E)) W O := fun _ hz => hz.1
  have dreg := hD.comp contDiff_fst.contDiffOn fstMap
  have treg := ht.comp contDiff_fst.contDiffOn fstMap
  have vreg := hv.comp contDiff_fst.contDiffOn fstMap
  apply orderedEntries_smooth
  intro a b
  simp only [Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Funded.covectorSquare,Matrix.of_apply,combination]
  apply ContDiffOn.add
  · apply ContDiffOn.sum
    intro i _
    have weight := ((contDiffOn_pi.mp dreg) i.val).mul ((contDiffOn_pi.mp treg) i.val)
    have hi := (contDiffOn_pi.mp ho) i
    exact weight.mul (((contDiffOn_pi.mp hi) a).mul ((contDiffOn_pi.mp hi) b))
  · apply ContDiffOn.sum
    intro bank _
    apply ContDiffOn.sum
    intro j _
    have vv := (contDiffOn_pi.mp vreg) bank
    have cv : ContDiffOn ℝ ∞ (fun z : X × Companion names E => C.mulVec (v z.1 bank) j) W := by
      change ContDiffOn ℝ ∞ (fun z => ∑ l, C j l * v z.1 bank l) W
      exact ContDiffOn.sum fun l _ => contDiffOn_const.mul ((contDiffOn_pi.mp vv) l)
    have hh := (contDiffOn_pi.mp ((contDiffOn_pi.mp hH) bank)) j
    exact cv.mul ((contDiffOn_pi.mp ((contDiffOn_pi.mp hh) a)) b)

end Assembly

section Affine

variable {H₀ M : Type*} [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H₀ M] [T2Space M] [IsManifold I ∞ M]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- The rectangular first-rank election supplies spanning on a fixed list
of exactly 2n names throughout the material chart. Its only marked variable
is the material point; the n+1 rectangular codimension pays for it. -/
theorem ae_chart_ordinary_spans (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ i)) (c : M)
    (b : Module.Basis (Fin n) ℝ E) (names : J ↪ N) (hcard : Fintype.card J = 2*n) (hn : 0 < n) :
    ∀ᵐ u ∂(volume : Measure (Fin p → ℝ)), ∀ y ∈ (extChartAt I c).target,
      Submodule.span ℝ (Set.range (ordinaryRead b names (markedAffineAtlasJets A coords f₀ c id (u,y)))) = ⊤ := by
  classical
  let order : Fin (2*n) ≃ J := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hcard])
  let fixed := order.toEmbedding.trans names
  have dimE : Module.finrank ℝ E = n := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin _)
  have fee : Module.finrank ℝ E < (n-(n-1))*(2*n-(n-1)) := by
    rw [dimE,show n-(n-1) = 1 by omega,one_mul]
    omega
  have hz := affineIndependentRankProjectionNull A coords f₀ hf b fixed c fee
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with u hu
  intro y hy
  let B := Matrix.of (affineIndependentFirstMatrix A coords f₀ b fixed c (u,y))
  have hr : n ≤ B.rank := by
    by_contra! h
    exact hu ⟨y,hy,show B.rank ≤ n-1 by omega⟩
  let g := ordinaryRead b names (markedAffineAtlasJets A coords f₀ c id (u,y))
  have cols : B.col = g ∘ order := rfl
  have ranges : Set.range B.col = Set.range g := by
    rw [cols,Set.range_comp,order.surjective.range_eq,Set.image_univ]
  apply Submodule.eq_top_of_finrank_eq
  apply le_antisymm (Submodule.finrank_le _)
  rw [Module.finrank_fin_fun]
  calc
    n ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range B.col)) := B.rank_eq_finrank_span_cols ▸ hr
    _ = Module.finrank ℝ (Submodule.span ℝ (Set.range g)) :=
      congrArg (fun S : Set (Fin n → ℝ) => Module.finrank ℝ (Submodule.span ℝ S)) ranges

end Affine

/-- A single marked support from actual input functions. Coefficients,
nuisance vectors and material footpoint are mark variables. Complementary
firsts and Hessians are read only from their own raw coordinates and
the full set of scalar values. Rank and null projection are derived below. -/
structure MaterialSupportChart (n q k m : ℕ) (E N X : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype N] [NormedAddCommGroup X] [NormedSpace ℝ X] where
  selected : Finset (Fin q)
  card : selected.card = 2*n
  names : selected ↪ N
  basis : Module.Basis (Fin n) ℝ E
  host : Set X
  hostOpen : IsOpen host
  foot : X → E
  footSmooth : ContDiffOn ℝ ∞ foot host
  D : X → Fin q → ℝ
  t : X → Fin q → ℝ
  v : X → Fin 2 → Fin m → ℝ
  C : Matrix (Fin k) (Fin m) ℝ
  other : X × Companion names E → {i : Fin q // i ∉ selected} → Fin n → ℝ
  H : X × Companion names E → Fin 2 → Fin k → Fin n → Fin n → ℝ
  DSmooth : ContDiffOn ℝ ∞ D host
  tSmooth : ContDiffOn ℝ ∞ t host
  vSmooth : ContDiffOn ℝ ∞ v host
  otherSmooth : ContDiffOn ℝ ∞ other (host ×ˢ univ)
  HSmooth : ContDiffOn ℝ ∞ H (host ×ˢ univ)

namespace MaterialSupportChart

variable {q k m : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable (S : MaterialSupportChart n q k m E N X)

/-- Material test with all q summands and *both* nuisance vectors. -/
def test (z : X × ScalarJets N E) : Matrix (Fin n) (Fin n) ℝ :=
  materialM1 (assembledFirst S.selected S.basis S.names S.other z) (S.H (z.1,companionRead S.names z.2))
    S.C (S.D z.1) (S.t z.1) (S.v z.1)

def active (x : X) : Prop := ∀ j : S.selected, S.D x j.val * S.t x j.val ≠ 0

/-- Every zero in a support on which the selected true coefficients are
nonzero. No generic spanning restriction is imposed upon its membership. -/
def zeroMarks (field : (Fin p → ℝ) × X → ScalarJets N E) : Set ((Fin p → ℝ) × X) :=
  {z | z.2 ∈ S.host ∧ S.active z.2 ∧ S.test (z.2,field z) = 0}

def spanningMarks (field : (Fin p → ℝ) × X → ScalarJets N E) : Set ((Fin p → ℝ) × X) :=
  {z | Submodule.span ℝ (Set.range (ordinaryRead S.basis S.names (field z))) = ⊤}

variable {H₀ M : Type*} [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H₀ M] [T2Space M] [IsManifold I ∞ M]

/-- Every active whole-material zero is excluded outside one null parameter
set. Rectangular rank handles the nonspanning points. The full symmetric
normal derivative handles the spanning points, on the identical raw family. -/
theorem projection_null (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ i)) (c : M)
    (hfoot : MapsTo S.foot S.host (extChartAt I c).target) (hn : 0 < n)
    (hdim : Module.finrank ℝ X < (n+1).choose 2) :
    volume (Prod.fst '' S.zeroMarks (markedAffineAtlasJets A coords f₀ c S.foot)) = 0 := by
  let field := markedAffineAtlasJets A coords f₀ c S.foot
  let R := S.zeroMarks field ∩ S.spanningMarks field
  let w (x : X) (j : S.selected) := S.D x j.val*S.t x j.val
  let rest := assembledRemainder S.selected S.names S.D S.t S.v S.C S.other S.H
  have hw : ContDiffOn ℝ ∞ w S.host := contDiffOn_pi.mpr fun j =>
    ((contDiffOn_pi.mp S.DSmooth) j.val).mul ((contDiffOn_pi.mp S.tSmooth) j.val)
  have hr := assembledRemainder_smooth S.selected S.names S.D S.t S.v S.C S.other S.H S.host
    S.DSmooth S.tSmooth S.vSmooth S.otherSmooth S.HSmooth
  have valid (z) (hz : z ∈ R) : z.2 ∈ S.host ∧ chartEquation S.basis S.names w rest (z.2,field z) = 0 ∧
      (∀ j, w z.2 j ≠ 0) ∧ Submodule.span ℝ (Set.range (ordinaryRead S.basis S.names (field z))) = ⊤ := by
    obtain ⟨⟨hhost,hweight,hzero⟩,hspan⟩ := hz
    refine ⟨hhost,?_,hweight,hspan⟩
    have he := assembled_eq_whole S.selected S.basis S.names S.D S.t S.v S.C S.other S.H (z.2,field z)
    change chartEquation S.basis S.names w rest (z.2,field z) = orderedEntries (S.test (z.2,field z)) at he
    rw [hzero] at he
    exact he
  let normal := normalChart field S.basis S.names w rest S.host S.hostOpen hw hr R valid hdim
  have hregular : volume (Prod.fst '' R) = 0 :=
    affineAtlasIncidenceProjectionNull A coords f₀ hf c S.foot normal S.footSmooth hfoot
  have hrank := ae_chart_ordinary_spans A coords f₀ hf c S.basis S.names
    (by simpa only [Fintype.card_coe] using S.card) hn
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hregular,hrank] with u hu hfull
  rintro ⟨⟨u',x⟩,hx,hproj⟩
  change u' = u at hproj
  subst u'
  apply hu
  refine ⟨(u,x),⟨hx,?_⟩,rfl⟩
  exact hfull (S.foot x) (hfoot hx.1)

/-- On the physical mark, the sharp fee follows from q = binom(n−1,2)
and the pulse/angle/two-vector inequality. -/
theorem physical_projection_null {f d : ℕ} (S : MaterialSupportChart n (f+1) k m E N (Mark n d f m))
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ i)) (c : M)
    (hfoot : MapsTo S.foot S.host (extChartAt I c).target) (hn : 0 < n)
    (hq : f+1 = (n-1).choose 2) (haux : d+1+2*m < n) :
    volume (Prod.fst '' S.zeroMarks (markedAffineAtlasJets A coords f₀ c S.foot)) = 0 :=
  S.projection_null A coords f₀ hf c hfoot hn (physical_mark_dim_lt hn hq haux)

end MaterialSupportChart

/-- One common election over every countable marked support. A previously
elected conull condition and an arbitrary nonempty open parameter window
can be imposed on this same original material family. -/
theorem elect_material_support_charts {q k m : ℕ} {H₀ M K : Type*}
    [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H₀ M] [T2Space M] [IsManifold I ∞ M] [Countable K]
    {X : K → Type*} [∀ j, NormedAddCommGroup (X j)] [∀ j, NormedSpace ℝ (X j)] [∀ j, FiniteDimensional ℝ (X j)]
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ i)) (c : K → M)
    (S : ∀ j, MaterialSupportChart n q k m E N (X j)) (hn : 0 < n)
    (hfoot : ∀ j, MapsTo (S j).foot (S j).host (extChartAt I (c j)).target)
    (hdim : ∀ j, Module.finrank ℝ (X j) < (n+1).choose 2) :
    let field := fun j => markedAffineAtlasJets A coords f₀ (c j) (S j).foot
    let avoids := fun u => ∀ j (x : X j), x ∈ (S j).host → (S j).active x → (S j).test (x,field j (u,x)) ≠ 0
    (∀ᵐ u ∂(volume : Measure (Fin p → ℝ)), avoids u) ∧
      ∀ (good : Set (Fin p → ℝ)), (∀ᵐ u ∂volume, u ∈ good) → ∀ V : Set (Fin p → ℝ), IsOpen V → V.Nonempty →
        ∃ u ∈ V, u ∈ good ∧ avoids u := by
  intro field avoids
  let bad (j : K) := Prod.fst '' (S j).zeroMarks (field j)
  have hz (j : K) : volume (bad j) = 0 := (S j).projection_null A coords f₀ hf (c j) (hfoot j) hn (hdim j)
  have ha : ∀ᵐ u ∂(volume : Measure (Fin p → ℝ)), avoids u := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_iUnion_null hz)] with u hu
    intro j x hx hactive hzero
    exact hu (mem_iUnion.mpr ⟨j,⟨(u,x),⟨hx,hactive,hzero⟩,rfl⟩⟩)
  refine ⟨ha,?_⟩
  intro good hg V hV hne
  exact ((frequently_ae_mem_iff.mpr (hV.measure_pos volume hne).ne').and_eventually (hg.and ha)).exists

end CriticalEmbedding.Incidence.LargeSupport
