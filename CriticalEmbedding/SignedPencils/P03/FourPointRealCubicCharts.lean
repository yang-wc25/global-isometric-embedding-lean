import CriticalEmbedding.SignedPencils.P03.RealCubicWitnessCharts
import CriticalEmbedding.SignedPencils.P03.FourPointCommonKernel

/-!
# Joint real cubic incidence on one moving kernel

The four points share their annihilator, their held kernel and the
completion map on its unmarked part. The chart coordinates consist of
four projective real annihilator charts and one copy of this completion.
The image is measured in the real coordinates of the original joint
kernel parameter, so projecting to the common kernel does not amount to
a separate choice of a kernel for each of the four points.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Submodule Set SignedPencilScratch
open scoped ContDiff TensorProduct

section Product

variable {r : ℕ} {V : Fin 4 → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)]
    {G : Type*} [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G]

/-- Read the ordered left rows at each point and the single completion. -/
def fourFrameParameterEquiv (V : Fin 4 → Type*) [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)] (G : Type*)
    [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G] (r : ℕ) :
    (((k : Fin 4 × Fin r) → V k.1) × G) ≃ₗ[ℝ]
      (((i : Fin 4) → RealRowCoordinates (Fin r → V i)) × RealRowCoordinates G) where
  toFun x := (fun i => realRowCoordinates (Fin r → V i) (fun j => x.1 (i,j)),realRowCoordinates G x.2)
  invFun y := (fun k => (realRowCoordinates (Fin r → V k.1)).symm (y.1 k.1) k.2,
    (realRowCoordinates G).symm y.2)
  left_inv x := by
    rcases x with ⟨x,g⟩
    apply Prod.ext
    · funext ⟨i,j⟩
      exact congrFun ((realRowCoordinates (Fin r → V i)).symm_apply_apply (fun j => x (i,j))) j
    · exact (realRowCoordinates G).symm_apply_apply g
  right_inv y := by
    rcases y with ⟨y,g⟩
    apply Prod.ext
    · funext i
      exact (realRowCoordinates (Fin r → V i)).apply_symm_apply (y i)
    · exact (realRowCoordinates G).apply_symm_apply g
  map_add' x y := by
    apply Prod.ext
    · funext i
      exact map_add (realRowCoordinates (Fin r → V i)) (fun j => x.1 (i,j)) (fun j => y.1 (i,j))
    · exact map_add (realRowCoordinates G) _ _
  map_smul' c x := by
    apply Prod.ext
    · funext i
      exact map_smul (realRowCoordinates (Fin r → V i)) c (fun j => x.1 (i,j))
    · exact map_smul (realRowCoordinates G) _ _

private abbrev RowTuples (V : Fin 4 → Type*) (G : Type*) (r : ℕ) :=
  ((k : Fin 4 × Fin r) → V k.1) × G

private abbrev JointDomain (m : Fin 4 → ℕ) (g : ℕ) :=
  ((i : Fin 4) → Fin (m i) → ℝ) × (Fin g → ℝ)

private def fourDomain (m : Fin 4 → ℕ) (g : ℕ) (U : (i : Fin 4) → Set (Fin (m i) → ℝ)) :
    Set (JointDomain m g) := {z | ∀ i, z.1 i ∈ U i}

private theorem fourDomain_open (m : Fin 4 → ℕ) (g : ℕ) (U : (i : Fin 4) → Set (Fin (m i) → ℝ))
    (hU : ∀ i, IsOpen (U i)) : IsOpen (fourDomain m g U) := by
  have he : fourDomain m g U = ⋂ i, (fun z : JointDomain m g => z.1 i) ⁻¹' U i := by
    ext z
    simp [fourDomain]
  rw [he]
  exact isOpen_iInter_of_finite (fun i => (hU i).preimage ((continuous_apply i).comp continuous_fst))

private theorem jointDomain_finrank (m : Fin 4 → ℕ) (g : ℕ) :
    finrank ℝ (JointDomain m g) = (∑ i, m i) + g := by
  change finrank ℝ (((i : Fin 4) → Fin (m i) → ℝ) × (Fin g → ℝ)) = _
  rw [Module.finrank_prod,Module.finrank_pi_fintype]
  simp [Module.finrank_pi]

private theorem rowTuples_finrank :
    finrank ℝ (RowTuples V G r) = (∑ i, r * finrank ℝ (V i)) + finrank ℝ G := by
  let E := fourFrameParameterEquiv V G r
  rw [E.finrank_eq,Module.finrank_prod,Module.finrank_pi_fintype]
  have hdim (i : Fin 4) : finrank ℝ (RealRowCoordinates (Fin r → V i)) = r * finrank ℝ (V i) := by
    rw [← (realRowCoordinates (Fin r → V i)).finrank_eq,Module.finrank_pi_fintype]
    simp
  simp_rw [hdim]
  rw [← (realRowCoordinates G).finrank_eq]

/-- Joint chart construction with arbitrary finite choices at each point.
Each left row is returned to its actual position in the kernel parameter. -/
theorem four_real_row_images_with_cost
    (cost : Fin 4 → ℕ) (I : Fin 4 → Type*) (A : (i : Fin 4) → (Fin r → V i) → Prop)
    (m : (i : Fin 4) → I i → ℕ)
    (U : (i : Fin 4) → (a : I i) → Set (Fin (m i a) → ℝ))
    (f : (i : Fin 4) → (a : I i) → (Fin (m i a) → ℝ) → RealRowCoordinates (Fin r → V i))
    (hU : ∀ i a, IsOpen (U i a) ∧ ContDiffOn ℝ ∞ (f i a) (U i a) ∧
      m i a + cost i + 1 = 2*r*r + r*finrank ℝ (V i))
    (hcover : ∀ i v, A i v → ∃ a, realRowCoordinates (Fin r → V i) v ∈ f i a '' U i a) :
    ∃ (d : ((i : Fin 4) → I i) → ℕ)
      (O : (a : (i : Fin 4) → I i) → Set (Fin (d a) → ℝ))
      (F : (a : (i : Fin 4) → I i) → (Fin (d a) → ℝ) → RealRowCoordinates (RowTuples V G r)),
      (∀ a, IsOpen (O a) ∧ ContDiffOn ℝ ∞ (F a) (O a) ∧
        d a + (∑ i, cost i) + 4 = 4*(2*r*r) + finrank ℝ (RowTuples V G r)) ∧
      ∀ t : RowTuples V G r, (∀ i, A i (fun j => t.1 (i,j))) →
        ∃ a, realRowCoordinates (RowTuples V G r) t ∈ F a '' O a := by
  classical
  let E := fourFrameParameterEquiv V G r
  let write := ((E.symm.trans (realRowCoordinates (RowTuples V G r))).toContinuousLinearEquiv)
  let D (a : (i : Fin 4) → I i) := JointDomain (fun i => m i (a i)) (finrank ℝ G)
  let H (a : (i : Fin 4) → I i) := (realRowCoordinates (D a)).symm.toContinuousLinearEquiv
  let T (a : (i : Fin 4) → I i) := fourDomain (fun i => m i (a i)) (finrank ℝ G) (fun i => U i (a i))
  let Q (a : (i : Fin 4) → I i) (z : D a) := write (fun i => f i (a i) (z.1 i),z.2)
  refine ⟨fun a => finrank ℝ (D a),fun a => H a ⁻¹' T a,fun a => Q a ∘ H a,?_,?_⟩
  · intro a
    have hT : IsOpen (T a) := fourDomain_open _ _ _ (fun i => (hU i (a i)).1)
    have hs : ContDiffOn ℝ ∞ (fun z : D a => fun i => f i (a i) (z.1 i)) (T a) := by
      apply contDiffOn_pi.mpr
      intro i
      have ev : ContDiff ℝ ∞ (fun z : JointDomain (fun i => m i (a i)) (finrank ℝ G) => z.1 i) :=
        (contDiff_apply ℝ (fun i : Fin 4 => Fin (m i (a i)) → ℝ) i).comp contDiff_fst
      exact (hU i (a i)).2.1.comp ev.contDiffOn (fun _ hz => hz i)
    have hQ : ContDiffOn ℝ ∞ (Q a) (T a) :=
      write.contDiff.comp_contDiffOn (hs.prodMk contDiff_snd.contDiffOn)
    refine ⟨hT.preimage (H a).continuous,hQ.comp (H a).contDiff.contDiffOn (fun _ h => h),?_⟩
    have hd : (∑ i, (m i (a i) + cost i + 1)) = ∑ i, (2*r*r + r*finrank ℝ (V i)) :=
      Finset.sum_congr rfl (fun i _ => (hU i (a i)).2.2)
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one] at hd
    have hdim : finrank ℝ (D a) = (∑ i,m i (a i)) + finrank ℝ G :=
      jointDomain_finrank (fun i => m i (a i)) (finrank ℝ G)
    change finrank ℝ (D a) + (∑ i, cost i) + 4 = 4*(2*r*r) + finrank ℝ (RowTuples V G r)
    rw [hdim,rowTuples_finrank (V:=V) (G:=G) (r:=r)]
    omega
  · intro t ht
    choose a z hz he using fun i => hcover i (fun j => t.1 (i,j)) (ht i)
    let s : D a := (z,realRowCoordinates G t.2)
    refine ⟨a,(H a).symm s,?_,?_⟩
    · change H a ((H a).symm s) ∈ T a
      rw [(H a).apply_symm_apply]
      exact hz
    · change Q a (H a ((H a).symm s)) = _
      rw [(H a).apply_symm_apply]
      have heq : (fun i => f i (a i) (z i)) = fun i => realRowCoordinates (Fin r → V i)
          (fun j => t.1 (i,j)) := funext he
      change write (fun i => f i (a i) (z i),realRowCoordinates G t.2) = _
      rw [heq]
      exact congrArg (realRowCoordinates (RowTuples V G r)) (E.symm_apply_apply t)

end Product

section ActualKernel

private local instance (priority := low) realChartSubspaceGroup {A : Type*}
    [AddCommMonoid A] [Module ℝ A] (H : Submodule ℝ A) : AddCommGroup H :=
  Module.addCommMonoidToAddCommGroup ℝ

variable {X E J : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [Fintype J] {r : ℕ}
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (u : Fin 4 → X) (R : (i : Fin 4) → Basis (Fin r) ℝ (rightAt W C (u i)))
    (L : (i : Fin 4) → Basis (Fin r) ℝ (leftAt W C (u i)))
    (P : Submodule ℝ X) (pick : Fin 2 ↪ Fin r)
    (a : MarkedKernelCoordinates (fourMarkedLeft W C u L) ℝ)
    (β : J → P) (mask : J → ℝ)

/-- All four finite projective and label pivot choices on the common
annihilator. No witnesses or annihilating matrices are inputs. -/
abbrev FourRealCubicPivots := (i : Fin 4) →
  RealFrozenPivot W P β mask (fourFrozenRows W C u R P pick i) r

private def FourRowFailure (i : Fin 4) (v : Fin r → fourFrozenRows W C u R P pick i) : Prop :=
  span ℝ (range (stressCubicColumn W P β mask (fun ν => (R i (pick ν) : X))
    (fun j => ((L i j : C.ker) : W) + (v j : W)))) ≠ ⊤

private theorem fourRealFrozenRowCharts (p e : ℕ)
    (hschur : ∀ i, Function.Surjective (intrinsicTerminalSchur W P C (u i)))
    (hgeneral : ∀ T : Finset J, T.card = p → span ℝ (β '' (T : Set J)) = ⊤)
    (hbudget : e+p ≤ (Finset.univ.filter (fun j => mask j ≠ 0)).card+1)
    (herase : ∀ T : Finset J, T.card = e → (∀ j ∈ T, mask j ≠ 0) →
      span ℝ (heldCubicSquare W P β mask '' (T : Set J)) = ⊤) :
    let Θ := FourKernelParameter W C u R L P pick a
    let I := FourRealCubicPivots W C u R P pick β mask
    ∃ (d : I → ℕ) (O : (s : I) → Set (Fin (d s) → ℝ))
      (f : (s : I) → (Fin (d s) → ℝ) → RealRowCoordinates Θ),
      (∀ s, IsOpen (O s) ∧ ContDiffOn ℝ ∞ (f s) (O s) ∧
        d s + (∑ i, finrank ℝ (fourFrozenRows W C u R P pick i)) + 4 =
          4*(2*r*r) + finrank ℝ Θ) ∧
      ∀ t : Θ, (∀ i, FourRowFailure W C u R L P pick β mask i (fun j => t.1 (i,j))) →
        ∃ s, realRowCoordinates Θ t ∈ f s '' O s := by
  classical
  let V := fourFrozenRows W C u R P pick
  let G := a.read.ker →ₗ[ℝ] fourFreeDirections W C u R
  let I := fun i => RealFrozenPivot W P β mask (V i) r
  let A := FourRowFailure W C u R L P pick β mask
  have covers (i : Fin 4) :
      ∃ (m : I i → ℕ) (O : (k : I i) → Set (Fin (m k) → ℝ))
        (f : (k : I i) → (Fin (m k) → ℝ) → RealRowCoordinates (Fin r → V i)),
        (∀ k, IsOpen (O k) ∧ ContDiffOn ℝ ∞ (f k) (O k) ∧
          m k + finrank ℝ (V i) + 1 = 2*r*r + r*finrank ℝ (V i)) ∧
        ∀ v, A i v → ∃ k, realRowCoordinates (Fin r → V i) v ∈ f k '' O k :=
    real_frozen_cubic_bad_finite_charts W P β mask (fourRightAnnihilator W C u R) (u i)
      (fun j => (R i j : X)) pick (fun j => ((L i j : C.ker) : W))
      (restrictedCubicSchur_onto_of_intrinsic W P C (u i) (L i) (R i) (hschur i))
      p e hgeneral hbudget herase
  choose m O f hU hc using covers
  exact four_real_row_images_with_cost (V := fun i => ↥(V i)) (G := G) (fun i => finrank ℝ (V i)) I A m O f hU hc

private def FourMovedConclusion (t : FourKernelParameter W C u R L P pick a) (H : Prop) : Prop :=
  ∃ C' : W →ₗ[ℝ] E, Function.Surjective C' ∧ finrank ℝ C'.ker = finrank ℝ C.ker ∧
    (∀ w, w ∈ C'.ker ↔ ∃ k : C.ker, (k : W) + fourDisplacement W C u R L P pick a t k = w) ∧
    (∀ i, rightAt W C' (u i) = rightAt W C (u i)) ∧
    ((∀ i, allPairsCubicFailure W C' (u i) (fun j => (β j : X)) mask) → H)

private theorem real_common_coordinates (T : Type*) [AddCommGroup T]
    [Module ℝ T] [FiniteDimensional ℝ T] (x : T) :
    fourPointCoordinates ℝ T x=realRowCoordinates T x := rfl

/-- Keep the original common measurement and only the right and left
frame data needed by the four real cubic tests. -/
private def CommonRealMotion (t : FourKernelParameter W C u R L P pick a) : Prop :=
  ∃ G : W →ₗ[ℝ] E,Function.Surjective G ∧ finrank ℝ G.ker=finrank ℝ C.ker ∧
    (∀ w, w∈G.ker ↔ ∃ k:C.ker,(k:W)+fourDisplacement W C u R L P pick a t k=w) ∧
    (∀ i,rightAt W G (u i)=rightAt W C (u i)) ∧
    ∀ i,∃ B : Basis (Fin r) ℝ (leftAt W G (u i)),∀ j,
      ((B j:G.ker):W)=((L i j:C.ker):W)+(t.1 (i,j):W)

private theorem project_real_motion_window (T : Type*) [AddCommGroup T] [Module ℝ T]
    [FiniteDimensional ℝ T] {Y : Type*} {P : T → Y → Prop} (Q : T → Prop)
    (witness : ∃ U : Set (FourPointCoordinates ℝ T), IsOpen U ∧ 0 ∈ U ∧
      ∀ t : T, fourPointCoordinates ℝ T t ∈ U → ∃ y : Y, P t y)
    (project : ∀ t y, P t y → Q t) :
    ∃ U : Set (RealRowCoordinates T), IsOpen U ∧ 0 ∈ U ∧
      ∀ t : T, realRowCoordinates T t ∈ U → Q t := by
  obtain ⟨U,openU,zero,read⟩ := witness
  refine ⟨U,openU,zero,?_⟩
  intro t ht
  have mem : fourPointCoordinates ℝ T t ∈ U := (real_common_coordinates T t).symm ▸ ht
  obtain ⟨y,hy⟩ := read t mem
  exact project t y hy

private theorem commonRealMotion_neighborhood (hC : Function.Surjective C) :
    let T := FourKernelParameter W C u R L P pick a
    ∃ U : Set (RealRowCoordinates T), IsOpen U ∧ 0 ∈ U ∧
      ∀ t : T, realRowCoordinates T t ∈ U → CommonRealMotion W C u R L P pick a t := by
  intro T
  refine project_real_motion_window T (CommonRealMotion W C u R L P pick a)
    (fourPoint_common_kernel_neighborhood (𝕂:=ℝ) (X:=X) (E:=E) (r:=r) W C u R L P pick a hC) ?_
  intro t G h
  exact ⟨G,h.1,h.2.1,h.2.2.1,fun i => (h.2.2.2.2.1 i).1,h.2.2.2.2.2.1⟩

private theorem real_row_failure_of_moved (t : FourKernelParameter W C u R L P pick a)
    (G : W→ₗ[ℝ] E) (i : Fin 4) (same : rightAt W G (u i)=rightAt W C (u i))
    (B : Basis (Fin r) ℝ (leftAt W G (u i)))
    (values : ∀ j,((B j : G.ker) : W)=((L i j : C.ker) : W)+(t.1 (i,j) : W))
    (fail : allPairsCubicFailure W G (u i) (fun j => (β j:X)) mask) :
    FourRowFailure W C u R L P pick β mask i (fun j => t.1 (i,j)) := by
  classical
  let b (ν : Fin 2) : rightAt W G (u i) := ⟨(R i (pick ν):X),by rw [same]; exact (R i (pick ν)).property⟩
  have h := intrinsic_failure_implies_real_stressCubicColumn_bad W G (u i) P β mask B b fail
  have he : (fun k => ((B k : G.ker) : W))=fun k => ((L i k : C.ker) : W)+(t.1 (i,k) : W) :=
    funext values
  rw [he] at h
  exact h

private theorem fourMovedChartWindow (hC : Function.Surjective C) :
    let Θ := FourKernelParameter W C u R L P pick a
    ∃ U : Set (RealRowCoordinates Θ),IsOpen U ∧ 0 ∈ U ∧
      ∀ hit : Θ → Prop,
        (∀ t : Θ,(∀ i, FourRowFailure W C u R L P pick β mask i (fun j => t.1 (i,j))) → hit t) →
        ∀ t : Θ,realRowCoordinates Θ t ∈ U → FourMovedConclusion W C u R L P pick a β mask t (hit t) := by
  intro Θ
  have neighborhood := commonRealMotion_neighborhood W C u R L P pick a hC
  let U : Set (RealRowCoordinates Θ) := Classical.choose neighborhood
  have neighborhood_spec := Classical.choose_spec neighborhood
  refine ⟨U,neighborhood_spec.1,neighborhood_spec.2.1,?_⟩
  intro hit covers t ht
  have motion : CommonRealMotion W C u R L P pick a t := neighborhood_spec.2.2 t ht
  let G : W →ₗ[ℝ] E := Classical.choose motion
  have motion_spec := Classical.choose_spec motion
  refine ⟨G,motion_spec.1,motion_spec.2.1,motion_spec.2.2.1,motion_spec.2.2.2.1,?_⟩
  intro fails
  apply covers t
  intro i
  let B : Basis (Fin r) ℝ (leftAt W G (u i)) := Classical.choose (motion_spec.2.2.2.2 i)
  have values := Classical.choose_spec (motion_spec.2.2.2.2 i)
  exact real_row_failure_of_moved W C u R L P pick a β mask t G i
    (motion_spec.2.2.2.1 i) B values (fails i)

private theorem assemble_four_chart_window {I T Y : Type*} [TopologicalSpace Y] [Zero Y]
    (coord : T → Y) (bad : T → Prop) (moved : T → Prop → Prop)
    (price : (d : I → ℕ) → ((s : I) → Set (Fin (d s) → ℝ)) →
      ((s : I) → (Fin (d s) → ℝ) → Y) → Prop)
    (charts : ∃ d O f,price d O f ∧ ∀ t,bad t → ∃ s,coord t ∈ f s '' O s)
    (window : ∃ U : Set Y,IsOpen U ∧ 0 ∈ U ∧ ∀ hit : T → Prop,
      (∀ t,bad t → hit t) → ∀ t,coord t ∈ U → moved t (hit t)) :
    ∃ U d O f,IsOpen U ∧ 0 ∈ U ∧ price d O f ∧
      ∀ t,coord t ∈ U → moved t (∃ s,coord t ∈ f s '' O s) := by
  obtain ⟨d,O,f,cost,cover⟩ := charts
  obtain ⟨U,opened,zero,move⟩ := window
  exact ⟨U,d,O,f,opened,zero,cost,move _ cover⟩

/-- Finite real smooth images for simultaneous intrinsic all-pairs
failure on the single moving kernel. The new measurement, its left
frames, and its four unchanged right spaces all come from this same
point of the Grassmann parameter. -/
theorem fourPoint_real_cubic_bad_charts (hC : Function.Surjective C) (p e : ℕ)
    (hschur : ∀ i, Function.Surjective (intrinsicTerminalSchur W P C (u i)))
    (hgeneral : ∀ T : Finset J, T.card = p → span ℝ (β '' (T : Set J)) = ⊤)
    (hbudget : e+p ≤ (Finset.univ.filter (fun j => mask j ≠ 0)).card+1)
    (herase : ∀ T : Finset J, T.card = e → (∀ j ∈ T, mask j ≠ 0) →
      span ℝ (heldCubicSquare W P β mask '' (T : Set J)) = ⊤) :
    let Θ := FourKernelParameter W C u R L P pick a
    let I := FourRealCubicPivots W C u R P pick β mask
    ∃ (U : Set (RealRowCoordinates Θ)) (d : I → ℕ) (O : (s : I) → Set (Fin (d s) → ℝ))
      (f : (s : I) → (Fin (d s) → ℝ) → RealRowCoordinates Θ),
      IsOpen U ∧ 0 ∈ U ∧
      (∀ s, IsOpen (O s) ∧ ContDiffOn ℝ ∞ (f s) (O s) ∧
        d s + (∑ i, finrank ℝ (fourFrozenRows W C u R P pick i)) + 4 =
          4*(2*r*r) + finrank ℝ Θ) ∧
      ∀ t : Θ, realRowCoordinates Θ t ∈ U →
        ∃ C' : W →ₗ[ℝ] E, Function.Surjective C' ∧ finrank ℝ C'.ker = finrank ℝ C.ker ∧
          (∀ w, w ∈ C'.ker ↔ ∃ k : C.ker, (k : W) + fourDisplacement W C u R L P pick a t k = w) ∧
          (∀ i, rightAt W C' (u i) = rightAt W C (u i)) ∧
          ((∀ i, allPairsCubicFailure W C' (u i) (fun j => (β j : X)) mask) →
            ∃ s, realRowCoordinates Θ t ∈ f s '' O s) := by
  exact assemble_four_chart_window (I := FourRealCubicPivots W C u R P pick β mask)
    (realRowCoordinates (FourKernelParameter W C u R L P pick a))
    (fun t => ∀ i,FourRowFailure W C u R L P pick β mask i (fun j => t.1 (i,j)))
    (FourMovedConclusion W C u R L P pick a β mask)
    (fun d O f => ∀ s,IsOpen (O s) ∧ ContDiffOn ℝ ∞ (f s) (O s) ∧
      d s + (∑ i, finrank ℝ (fourFrozenRows W C u R P pick i)) + 4 =
        4*(2*r*r) + finrank ℝ (FourKernelParameter W C u R L P pick a))
    (fourRealFrozenRowCharts W C u R L P pick a β mask p e hschur hgeneral hbudget herase)
    (fourMovedChartWindow W C u R L P pick a β mask hC)

/-- The exact row-source dimension equation implies the four-point cost
against the full joint parameter. This inequality uses natural addition,
so the statement also applies when a truncated lower bound is zero. -/
theorem fourPoint_real_dimension_cost {n h p m D : ℕ}
    (hn : finrank ℝ X = n) (hW : finrank ℝ W = n+h) (hP : finrank ℝ P ≤ p)
    (hd : m + (∑ i, finrank ℝ (fourFrozenRows W C u R P pick i)) + 4 = 4*(2*r*r) + D) :
    m + 4*h + 4 ≤ D + 4*(3*r+2*p+2*r*r) := by
  have hs := four_frozen_dimension_sum W C u R P pick hW hn hP
  omega

/-- For the constants in the signed pencil the real codimension exceeds
the entire slow marking dimension on an explicit absolute integer tail. -/
theorem fourPoint_real_cost_exceeds_mark {n m D : ℕ} (hn : 100000 ≤ n)
    (hd : m + 4*(n-1) + 4 ≤ D + 4*(3*96+2*(n/20)+2*96*96)) :
    m + (n+1+n/20) < D := by omega

end ActualKernel

end CriticalEmbedding.SignedPencils.P03

