import CriticalEmbedding.SignedPencils.P03.MovingMaterialCubicIncidence

/-!
# Matching the moving cubic incidence at its own original mark

The material mark is an output of the incidence chart. Substituting it
in the same raw readout imposes a full-rank equation in the original
rotation variables. This recovers those four direction fibers after a
single choice of raw parameters, with no second charge for the mark.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Submodule Filter Topology MeasureTheory SignedPencilScratch
open scoped ContDiff MeasureTheory

section Raw

variable {M A Y : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {p a : ℕ}
    (D : Set (RealChartSpace p × M)) (hD : IsOpen D)
    (F : RealChartSpace p × M → A) (hF : ContDiffOn ℝ ∞ F D)
    (hraw : ∀ z ∈ D, Function.Surjective (fderiv ℝ (fun q => F (q,z.2)) z.1))

include hD hF hraw in
/-- The full rank of the original raw reading pays the graph and
second-reading coordinates of this actual chart. Its own mark is
used in the equation for every chart parameter. -/
theorem same_mark_matching_direction_charts
    (O : Set (RealChartSpace a)) (hO : IsOpen O)
    (mark : RealChartSpace a → M) (γ : RealChartSpace a → A) (u : RealChartSpace a → Y)
    (hm : ContDiffOn ℝ ∞ mark O) (hg : ContDiffOn ℝ ∞ γ O) (hu : ContDiffOn ℝ ∞ u O) :
    ∃ (I : Type) (_ : Countable I) (m : I → ℕ) (V : ∀ i, Set (RealChartSpace (m i)))
      (g : ∀ i, RealChartSpace (m i) → RealChartSpace p × Y),
      (∀ i, IsOpen (V i) ∧ ContDiffOn ℝ ∞ (g i) (V i) ∧ m i+finrank ℝ A≤p+a) ∧
      ∀ (q : RealChartSpace p) t, t ∈ O → (q,mark t) ∈ D → F (q,mark t)=γ t →
        ∃ i, (q,u t) ∈ g i '' V i := by
  let E := RealChartSpace p × RealChartSpace a
  let domain : Set E := {z | z.2 ∈ O ∧ (z.1,mark z.2) ∈ D}
  let x := fun z : E => (z.1,mark z.2)
  let eqn := fun z : E => F (x z)-γ z.2
  let proj := fun z : E => (z.1,u z.2)
  have hopen : IsOpen domain := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have h₁ : ∀ᶠ w : E in 𝓝 z, w.2 ∈ O := continuousAt_snd.eventually (hO.mem_nhds hz.1)
    have hx : ContinuousAt x z := continuousAt_fst.prodMk
      ((hm.continuousOn.continuousAt (hO.mem_nhds hz.1)).comp continuousAt_snd)
    exact h₁.and (hx.eventually (hD.mem_nhds hz.2))
  have hsnd : MapsTo (Prod.snd : E → RealChartSpace a) domain O := fun _ hz => hz.1
  have hx : ContDiffOn ℝ ∞ x domain := contDiff_fst.contDiffOn.prodMk (hm.comp contDiff_snd.contDiffOn hsnd)
  have he : ContDiffOn ℝ ∞ eqn domain := (hF.comp hx (fun _ hz => hz.2)).sub (hg.comp contDiff_snd.contDiffOn hsnd)
  have hp : ContDiffOn ℝ ∞ proj domain := contDiff_fst.contDiffOn.prodMk (hu.comp contDiff_snd.contDiffOn hsnd)
  let B := domain ∩ eqn ⁻¹' {0}
  have hr (z : E) (hz : z ∈ B) : finrank ℝ A ≤ finrank ℝ (fderiv ℝ eqn z).range := by
    let insert := ContinuousLinearMap.inl ℝ (RealChartSpace p) (RealChartSpace a)
    let j (q : RealChartSpace p) : E := (q,z.2)
    let read (q : RealChartSpace p) := F (q,mark z.2)
    let slice (q : RealChartSpace p) := read q - γ z.2
    have hdiff : HasFDerivAt eqn (fderiv ℝ eqn z) z :=
      ((he.contDiffAt (hopen.mem_nhds hz.1)).differentiableAt (by simp)).hasFDerivAt
    have hi : HasFDerivAt j insert z.1 :=
      (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
    have hleft : HasFDerivAt (eqn ∘ j) ((fderiv ℝ eqn z).comp insert) z.1 :=
      hdiff.comp z.1 hi
    change HasFDerivAt slice ((fderiv ℝ eqn z).comp insert) z.1 at hleft
    have hmap : DifferentiableAt ℝ (fun q : RealChartSpace p => (q,mark z.2)) z.1 :=
      differentiableAt_id.prodMk (differentiableAt_const (mark z.2))
    have hFz : DifferentiableAt ℝ read z.1 :=
      ((hF.contDiffAt (hD.mem_nhds hz.1.2)).differentiableAt (by simp)).comp z.1
        hmap
    have hj := hFz.hasFDerivAt.sub (hasFDerivAt_const (γ z.2) z.1)
    rw [sub_zero] at hj
    change HasFDerivAt slice (fderiv ℝ read z.1) z.1 at hj
    have hs : (fderiv ℝ eqn z).comp insert = fderiv ℝ read z.1 := hleft.unique hj
    have hsub : Function.Surjective (fderiv ℝ eqn z) := by
      intro y
      obtain ⟨q,hq⟩ := hraw (x z) hz.1.2 y
      exact ⟨insert q,(DFunLike.congr_fun hs q).trans hq⟩
    rw [LinearMap.range_eq_top.mpr hsub,finrank_top]
  obtain ⟨I,m,V,g,hI,hg,hcov⟩ := projected_zero_set_rank_countable_charts
    domain hopen eqn he B (fun _ h => h) (finrank ℝ A) hr proj hp
  have hdim : finrank ℝ E=p+a := by simp [E,RealChartSpace,Module.finrank_prod]
  refine ⟨I,hI.to_subtype,m,V,g,fun i => ⟨(hg i).1,(hg i).2.1,hdim ▸ (hg i).2.2⟩,?_⟩
  intro q t ht hD' hagree
  exact mem_iUnion.mp (hcov ⟨(q,t),⟨⟨ht,hD'⟩,sub_eq_zero.mpr hagree⟩,rfl⟩)

end Raw

section Tuple

variable {M A X : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {k d G : ℕ} {I : Type*} [Countable I]
    (D : Set (RealChartSpace k × M)) (hD : IsOpen D)
    (F : RealChartSpace k × M → A) (hF : ContDiffOn ℝ ∞ F D)
    (hraw : ∀ z ∈ D, Function.Surjective (fderiv ℝ (fun q => F (q,z.2)) z.1))

include hD hF hraw in
/-- A single raw rotation avoids all represented marked failures on
every actual immersed direction patch. At each index the retained mark,
readout, and directions are evaluated on the same source parameter. -/
theorem ae_raw_cubic_fibers_same_mark
    (m : I → ℕ) (O : ∀ i, Set (RealChartSpace (m i)))
    (mark : ∀ i, RealChartSpace (m i) → M) (γ : ∀ i, RealChartSpace (m i) → A)
    (direction : ∀ i, RealChartSpace (m i) → Fin G → X)
    (hcost : ∀ i, m i < finrank ℝ A+G*d)
    (ho : ∀ i, IsOpen (O i)) (hm : ∀ i, ContDiffOn ℝ ∞ (mark i) (O i))
    (hγ : ∀ i, ContDiffOn ℝ ∞ (γ i) (O i)) (hd : ∀ i, ContDiffOn ℝ ∞ (direction i) (O i)) :
    ∀ᵐ q : RealChartSpace k, ∀ (V : Set (Fin G → RealChartSpace d))
      (φ : (Fin G → RealChartSpace d) → (Fin G → X)) (z : Fin G → RealChartSpace d),
      IsOpen V → z ∈ V → ContDiffAt ℝ ∞ φ z → Function.Injective (fderiv ℝ φ z) →
      ∃ w ∈ V, ∀ i t, t ∈ O i → (q,mark i t) ∈ D → F (q,mark i t)=γ i t → direction i t ≠ φ w := by
  classical
  choose A' hA m' V g hV hcov using fun i =>
    same_mark_matching_direction_charts D hD F hF hraw (O i) (ho i) (mark i) (γ i) (direction i) (hm i) (hγ i) (hd i)
  letI : ∀ i, Countable (A' i) := hA
  let K := (i : I) × A' i
  let dim := fun i : K => m' i.1 i.2
  let Ω := fun i : K => V i.1 i.2
  let param := fun (i : K) t => (g i.1 i.2 t).1
  let dir := fun (i : K) t => (g i.1 i.2 t).2
  have hdim (i : K) : dim i < k+G*d := by
    have h := (hV i.1 i.2).2.2
    have hh := hcost i.1
    change m' i.1 i.2 < _
    omega
  have hall := ae_directionTupleFiberRegular dim Ω param dir hdim
    (fun i => (hV i.1 i.2).2.1.fst.differentiableOn (by simp))
    (fun i => (hV i.1 i.2).2.1.snd.differentiableOn (by simp))
  filter_upwards [hall] with q hq
  intro V' φ z hV' hz hφ hi
  obtain ⟨w,hw,hmiss⟩ := hq V' φ z hV' hz hφ hi
  refine ⟨w,hw,?_⟩
  intro i t ht hD' heq he
  obtain ⟨j,y,hy,hval⟩ := hcov i q t ht hD' heq
  exact hmiss ⟨i,j⟩ y hy (congrArg Prod.fst hval) ((congrArg Prod.snd hval).trans he)

end Tuple

section Material

variable {M V X Z K H E J : Type*}
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [AddCommGroup E] [Module ℝ E] [Fintype J] {n k p : ℕ}
    (piv : Fin 4 → CubicWitnessPivot X ℝ) (D : Fin 4 → Submodule ℝ X)
    (R : (i : Fin 4) → Basis (Fin 96) ℝ (D i)) (pick : Fin 2 ↪ Fin 96)
    (split : (K × H) ≃L[ℝ] Z) (coord : (FourCompletionSlots 96 k → ℝ) ≃L[ℝ] K)

private local instance rawCubicDirFibersWAddCommGroup (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

abbrev MarkedMaterialCubicAxes (M V : Type*) := (M × V) × FourCubicAxes piv D

private theorem match_cost {m n k b c l : ℕ} (hn : 100000 ≤ n) (hslots : 4*96+k=n)
    (hm : b ≤ n+1+n/20) (hp : l ≤ n/20)
    (h : m+4*((n-1)-(3*96+2*l))+4 ≤
      b+c+(4*(n-1)+4*96*(n-96))+k*((n-1)-4*96)+4*(96*((n-1)-3*96))+4*(2*96*96)) :
    m < n*(n-1)+c+4*(n-1-96*96) := by
  have hs : n-96=k+3*96 := by omega
  have ht : n-1-3*96=(n-1-4*96)+96 := by omega
  have ha : (n-1-4*96)+4*96=n-1 := by omega
  have he : 4*96*(n-96)+k*(n-1-4*96)+4*(96*(n-1-3*96))=n*(n-1) := by
    calc
      _ = (4*96+k)*((n-1-4*96)+4*96) := by rw [hs,ht]; ring
      _ = _ := by rw [hslots,ha]
  omega

/-- A bad sample in one actual moving chart. The same original graph
slope, right planes, stress rows, label values and mask occur in all
conditions. Only the existence of actual kernel bases is required. -/
def movingMaterialCubicFailureAt
    (T : M × V → MaterialCubicOperator Z X) (β : M × V → J → X) (mask : M × V → J → ℝ)
    (p₀ e l : ℕ) (s : MarkedMaterialCubicAxes piv D M V) (g : K →L[ℝ] H)
    (C : materialCubicHeld (T s.1) →ₗ[ℝ] E) : Prop :=
  let W := materialCubicHeld (T s.1)
  let u := movingCubicDirection piv D s.2
  let b := movingCubicRight piv D R s.2
  Function.Injective (materialCubicForm (T s.1)) ∧
    (originalGrassmannSection split coord g).range.map (materialCubicRow (T s.1))=C.ker ∧
    (∀ i, span ℝ (range (b i)) = rightAt W C (u i)) ∧
    LinearIndependent ℝ (fun j : FourCubicIndex 96 => (W.subtype.flip (u j.1)).flip (b j.1 j.2)) ∧
    (∃ L : (i : Fin 4) → Basis (Fin 96) ℝ (leftAt W C (u i)),
      LinearIndependent ℝ (fun j : FourCubicIndex 96 => (L j.1 j.2 : C.ker))) ∧
    ∃ (P : Submodule ℝ X) (v : J → P), (∀ j, (v j : X)=β s.1 j) ∧ finrank ℝ P ≤ l ∧
      (∀ i, Function.Surjective (intrinsicTerminalSchur W P C (u i))) ∧
      (∀ A : Finset J, A.card=p₀ → span ℝ (v '' (A : Set J))=⊤) ∧
      e+p₀ ≤ (Finset.univ.filter (fun j => mask s.1 j ≠ 0)).card+1 ∧
      (∀ A : Finset J, A.card=e → (∀ j ∈ A, mask s.1 j≠0) →
        span ℝ (heldCubicSquare W P v (mask s.1) '' (A : Set J))=⊤) ∧
      ∀ i, allPairsCubicFailure W C (u i) (β s.1) (mask s.1)

include pick in
/-- Local original-parameter election for four cubic failures. The
input readout is precisely the pair consisting of the original
measured graph slope and second readings. Its actual chart mark is
retained in the matching equation. -/
theorem ae_original_raw_avoids_moving_cubic_tuples
    (hn : finrank ℝ X=n) (hZ : finrank ℝ Z=n+(n-1)) (hslots : 4*96+k=n) (hlarge : 100000≤n)
    (hmark : finrank ℝ M ≤ n+1+n/20) (hgraph : finrank ℝ (K →L[ℝ] H)=n*(n-1))
    (T : M × V → MaterialCubicOperator Z X) (β : M × V → J → X) (mask : M × V → J → ℝ)
    (U : Set (M × V)) (hU : IsOpen U) (hT : ContDiffOn ℝ ∞ T U)
    (hβ : ∀ j, ContDiffOn ℝ ∞ (fun s => β s j) U) (hm : ∀ j, ContDiffOn ℝ ∞ (fun s => mask s j) U)
    (Ω : Set (RealChartSpace p × M)) (hΩ : IsOpen Ω)
    (F : RealChartSpace p × M → (K →L[ℝ] H) × V) (hF : ContDiffOn ℝ ∞ F Ω)
    (hraw : ∀ z ∈ Ω, Function.Surjective (fderiv ℝ (fun q => F (q,z.2)) z.1))
    (s₀ : MarkedMaterialCubicAxes piv D M V) (hs₀ : s₀.1 ∈ U)
    (g₀ : K →L[ℝ] H) (C₀ : materialCubicHeld (T s₀.1) →ₗ[ℝ] E)
    (hinj : Function.Injective (materialCubicForm (T s₀.1)))
    (hG₀ : (originalGrassmannSection split coord g₀).range.map (materialCubicRow (T s₀.1))=C₀.ker)
    (hR₀ : ∀ i, span ℝ (range (movingCubicRight piv D R s₀.2 i)) =
      rightAt (materialCubicHeld (T s₀.1)) C₀ (movingCubicDirection piv D s₀.2 i))
    (hi₀ : LinearIndependent ℝ (fun j : FourCubicIndex 96 =>
      ((materialCubicHeld (T s₀.1)).subtype.flip (movingCubicDirection piv D s₀.2 j.1)).flip
      (movingCubicRight piv D R s₀.2 j.1 j.2))) (p₀ e l : ℕ) (hl : l ≤ n/20) :
    let d := n-1-96*96
    ∃ N : Set (MarkedMaterialCubicAxes piv D M V), IsOpen N ∧ s₀ ∈ N ∧
      (∀ᵐ q : RealChartSpace p, ∀ (O : Set (Fin 4 → RealChartSpace d))
        (φ : (Fin 4 → RealChartSpace d) → Fin 4 → RealRowCoordinates X) (z : Fin 4 → RealChartSpace d),
        IsOpen O → z ∈ O → ContDiffAt ℝ ∞ φ z → Function.Injective (fderiv ℝ φ z) →
        ∃ w ∈ O, ∀ s ∈ N, ∀ C : materialCubicHeld (T s.1) →ₗ[ℝ] E,
          (q,s.1.1) ∈ Ω → (F (q,s.1.1)).2=s.1.2 →
          movingMaterialCubicFailureAt piv D R split coord T β mask p₀ e l s (F (q,s.1.1)).1 C →
          (fun i => realRowCoordinates X (movingCubicDirection piv D s.2 i)) ≠ φ w) := by
  classical
  let S := MarkedMaterialCubicAxes piv D M V
  let U' : Set S := U ×ˢ univ
  let T' := fun z : S => T z.1
  let β' := fun z : S => β z.1
  let msk := fun z : S => mask z.1
  have hf : MapsTo (Prod.fst : S → M × V) U' U := fun _ hz => hz.1
  obtain ⟨N,I,hI,m,O,g,hN,hs,_,hd,hcov⟩ := actual_moving_material_cubic_incidence piv D R pick T'
    Prod.snd β' msk hn hZ hslots U' (hU.prod isOpen_univ) (hT.comp contDiff_fst.contDiffOn hf)
    contDiff_snd.contDiffOn (fun j => (hβ j).comp contDiff_fst.contDiffOn hf)
    (fun j => (hm j).comp contDiff_fst.contDiffOn hf) (originalGrassmannProjection split coord)
    s₀ ⟨hs₀,mem_univ _⟩ C₀ (originalGrassmannSection split coord g₀) hinj
    (originalGrassmannSection_projection split coord g₀) hG₀ hR₀ hi₀ p₀ e l
  letI : Countable I := hI
  let mark := fun i t => (g i t).1.1.1
  let γ := fun i t => (originalGrassmannReadout split coord (g i t).2,(g i t).1.1.2)
  let dirs := fun i t j => realRowCoordinates X (movingCubicDirection piv D (g i t).1.2 j)
  have hmark' (i) : ContDiffOn ℝ ∞ (mark i) (O i) := (hd i).2.1.fst.fst.fst
  have hγ (i) : ContDiffOn ℝ ∞ (γ i) (O i) :=
    ((originalGrassmannReadout_smooth split coord).comp_contDiffOn (hd i).2.1.snd).prodMk (hd i).2.1.fst.fst.snd
  have hdirs (i) : ContDiffOn ℝ ∞ (dirs i) (O i) := contDiffOn_pi.mpr fun j =>
    (movingCubicDirection_smooth piv D j).comp_contDiffOn (hd i).2.1.fst.snd
  have hdim : finrank ℝ S=finrank ℝ M+finrank ℝ V+(4*(n-1)+4*96*(n-96)) := by
    change finrank ℝ ((M × V) × FourCubicAxes piv D)=_
    rw [Module.finrank_prod,Module.finrank_prod,fourCubicAxes_dimension piv D R hn]
  have hcost (i) : m i < finrank ℝ ((K →L[ℝ] H) × V)+4*(n-1-96*96) := by
    rw [Module.finrank_prod,hgraph]
    apply match_cost hlarge hslots hmark hl
    have h := (hd i).2.2
    rwa [hdim] at h
  have hall := ae_raw_cubic_fibers_same_mark Ω hΩ F hF hraw m O mark γ dirs hcost
    (fun i => (hd i).1) hmark' hγ hdirs
  refine ⟨N,hN,hs,?_⟩
  filter_upwards [hall] with q hq
  intro U₁ φ z ho hz hφ hi
  obtain ⟨w,hw,hmiss⟩ := hq U₁ φ z ho hz hφ hi
  refine ⟨w,hw,?_⟩
  intro s hs C hΩ' hsecond hbad heq
  obtain ⟨hM,hG,hR,hI,⟨L,hL⟩,P,v,hv,hpdim,hσ,hgen,hbudget,herase,hbad⟩ := hbad
  let slope := (F (q,s.1.1)).1
  obtain ⟨i,t,ht,hout⟩ := hcov s hs C (originalGrassmannSection split coord slope)
    hM (originalGrassmannSection_projection split coord slope) hG hR hI L hL P v hv hpdim hσ hgen hbudget herase hbad
  have hm' : mark i t = s.1.1 := congrArg (fun z => z.1.1.1) hout
  have hγ' : γ i t = (slope,s.1.2) := by simp only [γ,hout,originalGrassmannSection_readout]
  have hd' : dirs i t = fun j => realRowCoordinates X (movingCubicDirection piv D s.2 j) := by
    simp only [dirs,hout]
  exact hmiss i t ht (hm'.symm ▸ hΩ') (by rw [hm',hγ']; exact Prod.ext rfl hsecond) (hd'.trans heq)

end Material

end CriticalEmbedding.SignedPencils.P03
