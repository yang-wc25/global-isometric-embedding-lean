import CriticalEmbedding.SignedPencils.P03.VariableCubicGrassmannCompletion
import CriticalEmbedding.SignedPencils.P03.FourPointFiberRecovery

/-!
# Four varying direction charts in the original material Grassmann fiber

A single augmented base consists of the moving direction and right-plane
axes and the free columns in the common stacked kernel. Every marked
row is then inserted in the smooth unfrozen frame on those axes. The
finite projective witness charts charge the simultaneous cubic equations.
Reading the completed columns recovers the original section of each
measured kernel, retaining the four moving directions in the output.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Module Submodule Filter Topology SignedPencilScratch
open scoped ContDiff

section Decode

variable {X S : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) {r : ℕ} {a : Fin 4 → ℕ}

local instance variableCubicAtlasDecodeHeldFormsAddCommGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
local instance variableCubicAtlasDecodeFormSubspaceAddCommGroup (A : Submodule ℝ W) : AddCommGroup A := Module.addCommMonoidToAddCommGroup ℝ

/-- The actual rectangular basis coefficients of the four left frames
give all their prescribed ambient rows simultaneously. -/
private theorem exists_moving_left_row_coefficients
    (f : (i : Fin 4) → S → Fin (a i) → CubicKernelCoordinates W)
    (s : S) (A : Fin 4 → Submodule ℝ W)
    (B : ∀ i, Basis (Fin (a i)) ℝ (A i))
    (hB : ∀ i j, (B i j : W) = (cubicKernelCoordinatesEquiv W).symm (f i s j))
    (Q : Fin 4 → Fin r → W) (hQ : ∀ i j, Q i j ∈ A i) :
    ∃ x : FourFullLeftRowCoordinates r a, ∀ i j, fourMovingLeftRows W f s x i j = Q i j := by
  let w := fun i j => (⟨Q i j,hQ i j⟩ : A i)
  let x := fun i j => (B i).equivFun (w i j)
  refine ⟨x,?_⟩
  intro i j
  have h := congrArg (A i).subtype ((B i).sum_repr (w i j))
  change (cubicKernelCoordinatesEquiv W).symm (∑ l, (B i).equivFun (w i j) l • f i s l) = (w i j : W)
  rw [map_sum]
  simp only [map_smul,← hB,Basis.equivFun_apply]
  simp only [map_sum,map_smul] at h
  simpa only [Submodule.subtype_apply] using h

private theorem fourMovingLeftCoordinates_smooth
    (f : (i : Fin 4) → S → Fin (a i) → CubicKernelCoordinates W)
    (O : Set S) (hf : ∀ i j, ContDiffOn ℝ ∞ (fun s => f i s j) O)
    (i : Fin 4) (l : Fin r) :
    ContDiffOn ℝ ∞ (fun z : S × FourFullLeftRowCoordinates r a =>
      fourMovingLeftCoordinates W f z.1 z.2 i l) (O ×ˢ univ) := by
  apply ContDiffOn.sum
  intro j _
  have hj : ContDiff ℝ ∞ (fun z : S × FourFullLeftRowCoordinates r a => z.2 i l j) := by fun_prop
  exact hj.contDiffOn.smul ((hf i j).comp contDiff_fst.contDiffOn (fun z hz => hz.1))

end Decode

section PivotCharts

variable {X J : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] [Fintype J]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (P : Submodule ℝ X)
    (β : J → P) (mask : J → ℝ) {r k : ℕ}
    (piv : Fin 4 → CubicWitnessPivot X ℝ)
    (D : Fin 4 → Submodule ℝ X) (R : (i : Fin 4) → Basis (Fin r) ℝ (D i))
    (pick : Fin 2 ↪ Fin r)

local instance variableCubicAtlasPivotChartsHeldFormsAddCommGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
local instance variableCubicAtlasPivotChartsFormSubspaceAddCommGroup (A : Submodule ℝ W) : AddCommGroup A := Module.addCommMonoidToAddCommGroup ℝ

private abbrev Slot (r k : ℕ) := FourCompletionSlots r k
private abbrev Ax := FourCubicAxes piv D
private abbrev EW := CubicKernelCoordinates W
private abbrev KernelSection := (Slot r k → ℝ) →L[ℝ] EW W

/-- Select only the open matrix pivot of an already parametrized
column array. Composition with its inverse readout keeps exactly the
same source dimension and the same original axes. -/
private theorem read_graph_chart {S V : Type*}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ρ : EW W →L[ℝ] (Slot r k → ℝ)) (U : Set S) (hU : IsOpen U)
    (f : S → V × (Slot r k → EW W)) (hf : ContDiffOn ℝ ∞ f U) :
    ∃ (O : Set S) (g : S → V × KernelSection W (r := r) (k := k)),
      IsOpen O ∧ ContDiffOn ℝ ∞ g O ∧
      ∀ x ∈ U, (f x).2 ∈ sharedGrassmannFrameOpen ρ →
        x ∈ O ∧ g x = ((f x).1,sharedGrassmannSection ρ (f x).2) := by
  let O := U ∩ (fun z => (f z).2) ⁻¹' sharedGrassmannFrameOpen ρ
  have hO : IsOpen O := hf.snd.continuousOn.isOpen_inter_preimage hU (sharedGrassmannFrameOpen_open ρ)
  refine ⟨O,fun z => ((f z).1,sharedGrassmannSection ρ (f z).2),hO,?_,?_⟩
  · exact (hf.fst.mono inter_subset_left).prodMk ((sharedGrassmannSection_smooth ρ).comp
      (hf.snd.mono inter_subset_left) (fun _ h => h.2))
  · intro z hz h
    exact ⟨⟨hz,h⟩,rfl⟩

/-- A true chart of the joint axes and the completed original kernel.
The full-row eligibility data are the geometric data at a single
sample, and the finite completion pivots have already been paid. -/
private theorem joint_charts_with_completion
    {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    (ρ : EW W →L[ℝ] (Slot r k → ℝ)) (U : Set (Ax piv D)) (hU : IsOpen U)
    (a : Fin 4 → ℕ) (f : (i : Fin 4) → Ax piv D → Fin (a i) → EW W)
    (hf : ∀ i j, ContDiffOn ℝ ∞ (fun s => f i s j) U)
    (completion : (Fin k → Slot r k) → Ax piv D × (Fin k → N) → Fin k → EW W)
    (hc : ∀ p, ContDiffOn ℝ ∞ (completion p) (U ×ˢ univ))
    (d p e : ℕ) (hgen : ∀ T : Finset J, T.card = p → span ℝ (β '' (T : Set J)) = ⊤)
    (hbud : e+p ≤ (Finset.univ.filter (fun j => mask j ≠ 0)).card+1)
    (herase : ∀ T : Finset J, T.card = e → (∀ j ∈ T, mask j ≠ 0) →
      span ℝ (heldCubicSquare W P β mask '' (T : Set J)) = ⊤) :
    ∃ (I : Type) (_ : Countable I) (m : I → ℕ) (V : ∀ i, Set (RealChartSpace (m i)))
      (g : ∀ i, RealChartSpace (m i) → Ax piv D × KernelSection W (r := r) (k := k)),
      (∀ i, IsOpen (V i) ∧ ContDiffOn ℝ ∞ (g i) (V i) ∧
        m i+d+4 ≤ finrank ℝ (Ax piv D)+k*finrank ℝ N+(∑ i,r*a i)+4*(2*r*r)) ∧
      ∀ s ∈ U, ∀ x : FourFullLeftRowCoordinates r a,
        eligibleMovingRowSample W P a (fun t => (movingCommonReadings W piv D R t).ker)
          (movingCubicDirection piv D) (movingCubicRight piv D R) pick f d (s,x) →
        (∀ i, span ℝ (range (stressCubicColumn W P β mask (movingCubicRight piv D R s i ∘ pick)
          (fourMovingLeftRows W f s x i))) ≠ ⊤) →
        ∀ q w, let v := Sum.elim (fun ij : FourCubicIndex r =>
          fourMovingLeftCoordinates W f s x ij.1 ij.2) (completion q (s,w))
          v ∈ sharedGrassmannFrameOpen ρ → ∃ i, (s,sharedGrassmannSection ρ v) ∈ g i '' V i := by
  classical
  let S := Ax piv D × (Fin k → N)
  let O : Set S := U ×ˢ univ
  let A := FourFullLeftRowCoordinates r a
  let X₀ := fun s : S => (movingCommonReadings W piv D R s.1).ker
  let u := fun s : S => movingCubicDirection piv D s.1
  let right := fun s : S => movingCubicRight piv D R s.1
  let fr := fun (i : Fin 4) (s : S) => f i s.1
  let proj := fun (l : Fin k → Slot r k) (z : S × A) =>
    (z.1.1,Sum.elim (fun ij : FourCubicIndex r => fourMovingLeftCoordinates W fr z.1 z.2 ij.1 ij.2)
      (completion l z.1))
  have hfr (i j) : ContDiffOn ℝ ∞ (fun s : S => fr i s j) O :=
    (hf i j).comp contDiff_fst.contDiffOn (fun _ h => h.1)
  have hr (i j) : ContDiffOn ℝ ∞ (fun s : S => realRowCoordinates X (right s i j)) O :=
    ((movingCubicRight_smooth piv D R i j).comp contDiff_fst).contDiffOn
  have hp (l) : ContDiffOn ℝ ∞ (proj l) (O ×ˢ univ) := by
    apply ContDiffOn.prodMk
    · exact contDiff_fst.fst.contDiffOn
    · apply contDiffOn_pi.mpr
      intro j
      cases j with
      | inl i => exact fourMovingLeftCoordinates_smooth W fr O hfr i.1 i.2
      | inr j => exact (contDiffOn_pi.mp (hc l) j).comp contDiff_fst.contDiffOn (fun _ h => h.1)
  choose I hI m V g hg hcov using fun l => moving_four_cubic_bad_row_charts W P β mask a
    X₀ u right pick fr O (hU.prod isOpen_univ) hfr hr d p e hgen hbud herase (proj l) (hp l)
  letI : ∀ l, Countable (I l) := hI
  let K := (l : Fin k → Slot r k) × I l
  choose U' g' hU' hg' hread using fun z : K => read_graph_chart W ρ
    (V z.1 z.2) (hg z.1 z.2).1 (g z.1 z.2) (hg z.1 z.2).2.1
  refine ⟨K,inferInstance,fun z => m z.1 z.2,U',g',?_,?_⟩
  · intro z
    have hdim := (hg z.1 z.2).2.2
    have hS : finrank ℝ S = finrank ℝ (Ax piv D)+k*finrank ℝ N := by
      simp [S,Module.finrank_prod,Module.finrank_pi_fintype]
    rw [hS] at hdim
    exact ⟨hU' z,hg' z,hdim⟩
  · intro s hs x hel hbad q w
    dsimp only
    intro hpiv
    let z : S × A := ((s,w),x)
    obtain ⟨l,t,ht,he⟩ := hcov q z ⟨hs,mem_univ _⟩ hel hbad
    let i : K := ⟨q,l⟩
    have h := hread i t ht
    rw [he] at h
    obtain ⟨hmem,hout⟩ := h hpiv
    exact ⟨i,t,hmem,hout⟩

end PivotCharts

section ActualAxes

variable {X E J : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [Fintype J]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (P : Submodule ℝ X)
    (β : J → P) (mask : J → ℝ) {r k : ℕ}
    (piv : Fin 4 → CubicWitnessPivot X ℝ)
    (D : Fin 4 → Submodule ℝ X) (R : (i : Fin 4) → Basis (Fin r) ℝ (D i))
    (pick : Fin 2 ↪ Fin r)

local instance variableCubicAtlasActualAxesHeldFormsAddCommGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
local instance variableCubicAtlasActualAxesFormSubspaceAddCommGroup (A : Submodule ℝ W) : AddCommGroup A := Module.addCommMonoidToAddCommGroup ℝ

/-- The varying common, unfrozen, and frozen spaces have the required
dimensions at every actual independent tuple, including away from the
initial sample in the chart. -/
private theorem actual_axes_dimensions
    (C : W →ₗ[ℝ] E) (s : Ax piv D)
    (hR : ∀ i, span ℝ (range (movingCubicRight piv D R s i)) = rightAt W C (movingCubicDirection piv D s i))
    (hr : LinearIndependent ℝ (fun j : FourCubicIndex r =>
      (W.subtype.flip (movingCubicDirection piv D s j.1)).flip (movingCubicRight piv D R s j.1 j.2)))
    {n h : ℕ} (hn : finrank ℝ X = n) (hW : finrank ℝ W = n+h) :
    (∀ i, finrank ℝ (movingUnfrozenConstraint W piv D R s i).ker = h-3*r) ∧
    4*(h-(3*r+2*finrank ℝ P)) ≤ ∑ i, finrank ℝ (frozenCubicRows W P
      (movingCommonReadings W piv D R s).ker (movingCubicDirection piv D s i)
      (movingCubicRight piv D R s i ∘ pick)) := by
  obtain ⟨B,hB,hcommon,hun,_⟩ :=
    exists_variable_cubic_actual_spaces W P piv D R pick C s hR
  have hdual : LinearIndependent ℝ (fun j : FourCubicIndex r =>
      (W.subtype.flip (movingCubicDirection piv D s j.1)).flip (B j.1 j.2 : X)) := by
    simpa only [hB] using hr
  refine ⟨?_,?_⟩
  · intro i
    rw [hun i]
    have h := fourUnfrozenRows_exact_dimension W C (movingCubicDirection piv D s) B i hn hW hdual
    omega
  · have hf (i : Fin 4) : h-(3*r+2*finrank ℝ P) ≤ finrank ℝ (frozenCubicRows W P
        (movingCommonReadings W piv D R s).ker (movingCubicDirection piv D s i)
        (movingCubicRight piv D R s i ∘ pick)) := by
      rw [hcommon]
      have h' := fourPoint_frozen_dimension W C (movingCubicDirection piv D s) B P i
        (movingCubicRight piv D R s i ∘ pick)
      omega
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) (fun i _ => hf i))

private theorem actual_section_common_zero (C : W →ₗ[ℝ] E) (s : Ax piv D)
    (G : KernelSection W (r := r) (k := k))
    (hG : G.range = C.ker.map (cubicKernelCoordinatesEquiv W).toLinearMap)
    (hR : ∀ i, span ℝ (range (movingCubicRight piv D R s i)) =
      rightAt W C (movingCubicDirection piv D s i)) :
    ∀ z, movingCommonCoordinateOperator W piv D R s (G z) = 0 := by
  choose B hB using fun i => movingCubicRight_basis piv D R s i _ (hR i)
  have hc := movingCommonReadings_actual W piv D R C s B hB
  intro z
  have hz : G z ∈ G.range := ⟨z,rfl⟩
  rw [hG] at hz
  obtain ⟨w,hw,he⟩ := hz
  have hmem := fourRightAnnihilator_contains_kernel W C (movingCubicDirection piv D s) B hw
  rw [← hc] at hmem
  have hzero : movingCommonReadings W piv D R s w = 0 := hmem
  change cubicKernelCoordinatesEquiv W w = G z at he
  rw [← he,movingCommonCoordinateOperator_apply,hzero,map_zero]

/-- Uniform chart cost obtained after putting the actual frame ranks,
the stacked-kernel nullity, and the changing directions in one model. -/
private theorem moving_graph_cost {n h r k d w m : ℕ} (hn : 4*r+k=n) (hh : w+4*r=h)
    (hrow : m+d+4 ≤ 4*(n-1)+4*r*(n-r)+k*w+4*(r*(h-3*r))+4*(2*r*r)) :
    m+d+4 ≤ 4*(n-1)+n*h+4*(2*r*r) := by
  have hn' : n-r = k+3*r := by omega
  have hh' : h-3*r = w+r := by omega
  rw [hn',hh'] at hrow
  have he : 4*r*(k+3*r)+k*w+4*(r*(w+r)) = n*h := by
    rw [← hn,← hh]
    ring
  omega

include pick in
/-- A countable family of smooth real images in the *original* full
Grassmann chart covers every actual four-point cubic failure in a
neighborhood of the moving axes. Both the direction tuple and the full
section vary; no witness, new failure table, or surrogate kernel is
needed in the covering assertion. -/
theorem actual_varying_four_cubic_grassmann_charts
    {n h : ℕ} (hn : finrank ℝ X = n) (hW : finrank ℝ W = n+h) (hslots : 4*r+k=n)
    (ρ : EW W →L[ℝ] (Slot r k → ℝ))
    (s₀ : Ax piv D) (C₀ : W →ₗ[ℝ] E) (G₀ : KernelSection W (r := r) (k := k))
    (hρ₀ : ∀ z, ρ (G₀ z) = z)
    (hG₀ : G₀.range = C₀.ker.map (cubicKernelCoordinatesEquiv W).toLinearMap)
    (hR₀ : ∀ i, span ℝ (range (movingCubicRight piv D R s₀ i)) =
      rightAt W C₀ (movingCubicDirection piv D s₀ i))
    (hi₀ : LinearIndependent ℝ (fun j : FourCubicIndex r =>
      (W.subtype.flip (movingCubicDirection piv D s₀ j.1)).flip (movingCubicRight piv D R s₀ j.1 j.2)))
    (p e : ℕ) (hgen : ∀ T : Finset J, T.card=p → span ℝ (β '' (T : Set J))=⊤)
    (hbudget : e+p ≤ (Finset.univ.filter (fun j => mask j ≠ 0)).card+1)
    (herase : ∀ T : Finset J, T.card=e → (∀ j ∈ T, mask j ≠ 0) →
      span ℝ (heldCubicSquare W P β mask '' (T : Set J))=⊤) :
    ∃ (U : Set (Ax piv D)) (I : Type) (_ : Countable I) (m : I → ℕ)
      (V : ∀ i, Set (RealChartSpace (m i)))
      (g : ∀ i, RealChartSpace (m i) → Ax piv D × KernelSection W (r := r) (k := k)),
      IsOpen U ∧ s₀ ∈ U ∧
      (∀ i, IsOpen (V i) ∧ ContDiffOn ℝ ∞ (g i) (V i) ∧
        m i+4*(h-(3*r+2*finrank ℝ P))+4 ≤ 4*(n-1)+n*h+4*(2*r*r)) ∧
      ∀ s ∈ U, ∀ (C : W →ₗ[ℝ] E) (G : KernelSection W (r := r) (k := k)),
        (∀ z, ρ (G z)=z) → G.range = C.ker.map (cubicKernelCoordinatesEquiv W).toLinearMap →
        (∀ i, span ℝ (range (movingCubicRight piv D R s i)) = rightAt W C (movingCubicDirection piv D s i)) →
        LinearIndependent ℝ (fun j : FourCubicIndex r =>
          (W.subtype.flip (movingCubicDirection piv D s j.1)).flip (movingCubicRight piv D R s j.1 j.2)) →
        ∀ L : (i : Fin 4) → Basis (Fin r) ℝ (leftAt W C (movingCubicDirection piv D s i)),
          LinearIndependent ℝ (fun j : FourCubicIndex r => (L j.1 j.2 : C.ker)) →
          (∀ i, Function.Surjective (intrinsicTerminalSchur W P C (movingCubicDirection piv D s i))) →
          (∀ i, allPairsCubicFailure W C (movingCubicDirection piv D s i) (fun j => (β j : X)) mask) →
          ∃ i, (s,G) ∈ g i '' V i := by
  classical
  let T := movingCommonCoordinateOperator W piv D R
  let N := (ρ.prod (T s₀)).ker
  let a := fun i => finrank ℝ (movingUnfrozenConstraint W piv D R s₀ i).ker
  let fee := 4*(h-(3*r+2*finrank ℝ P))
  obtain ⟨U₁,complete,hU₁,h₁,hc,hdN,hrec⟩ := moving_actual_graph_completion W piv D R ρ s₀ G₀ hρ₀
    (actual_section_common_zero W piv D R C₀ s₀ G₀ hG₀ hR₀) hi₀
  obtain ⟨U₂,_,f,_,hU₂,h₂,_,hf,_,hrep⟩ := four_variable_cubic_kernel_frames W P piv D R pick s₀
  let U := U₁ ∩ U₂
  have hU : IsOpen U := hU₁.inter hU₂
  have hframe (i j) : ContDiffOn ℝ ∞ (fun s => f i s j) U := (hf i j).mono inter_subset_right
  have hcomplete (l) : ContDiffOn ℝ ∞ (complete l) (U ×ˢ univ) :=
    (hc l).mono (fun y hy => ⟨hy.1.1,mem_univ _⟩)
  obtain ⟨I,hI,m,V,g,hg,hcharts⟩ := joint_charts_with_completion W P β mask piv D R pick (N := N)
    ρ U hU a f hframe complete hcomplete fee p e hgen hbudget herase
  have ha := (actual_axes_dimensions W P piv D R pick C₀ s₀ hR₀ hi₀ hn hW).1
  have hsum : (∑ i,r*a i)=4*(r*(h-3*r)) := by
    simp only [a,ha,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  have hN : finrank ℝ N + 4*r = h := by
    change finrank ℝ N+(4*r+k)+4*r=finrank ℝ W at hdN
    omega
  have haxes := fourCubicAxes_dimension piv D R hn
  refine ⟨U,I,hI,m,V,g,hU,⟨h₁,h₂⟩,?_,?_⟩
  · intro i
    have hh := (hg i).2.2
    rw [hsum,haxes] at hh
    exact ⟨(hg i).1,(hg i).2.1,moving_graph_cost hslots hN hh⟩
  · intro s hs C G hρ hG hR hi L hLI hσ hbad
    let u := movingCubicDirection piv D s
    let X₀ := (movingCommonReadings W piv D R s).ker
    let A (i : Fin 4) : Submodule ℝ W := X₀ ⊓ (W.subtype.flip (u i)).ker
    obtain ⟨Z,hZ,hX,_,_⟩ := exists_variable_cubic_actual_spaces W P piv D R pick C s hR
    obtain ⟨hA,hfee⟩ := actual_axes_dimensions W P piv D R pick C s hR hi hn hW
    have hdim (i : Fin 4) : finrank ℝ (movingUnfrozenConstraint W piv D R s i).ker = a i :=
      (hA i).trans (ha i).symm
    choose B hB using fun i => (hrep s hs.2).2.1 i (hdim i)
    have hmod (i : Fin 4) : (movingUnfrozenConstraint W piv D R s i).ker = A i :=
      movingUnfrozenConstraint_kernel W piv D R s i
    let B' := fun i => (B i).map (LinearEquiv.ofEq _ _ (hmod i))
    have hB' (i j) : (B' i j : W) = (cubicKernelCoordinatesEquiv W).symm (f i s j) := hB i j
    let Q := fun (i : Fin 4) (j : Fin r) => ((L i j : C.ker) : W)
    have hQ (i j) : Q i j ∈ A i := by
      refine ⟨?_,(L i j).property⟩
      change Q i j ∈ (movingCommonReadings W piv D R s).ker
      rw [hX]
      exact fourRightAnnihilator_contains_kernel W C u Z (L i j : C.ker).property
    obtain ⟨x,hx⟩ := exists_moving_left_row_coefficients W f s A B' hB' Q hQ
    have hrows (i) : fourMovingLeftRows W f s x i = Q i := funext (hx i)
    have hsur (i) := restrictedCubicSchur_onto_of_intrinsic W P C (u i) (L i) (Z i) (hσ i)
    have hel : eligibleMovingRowSample W P a (fun t => (movingCommonReadings W piv D R t).ker)
        (movingCubicDirection piv D) (movingCubicRight piv D R) pick f fee (s,x) := by
      refine ⟨⟨B',hB'⟩,?_,hfee⟩
      intro i
      rw [hrows]
      simpa only [hZ] using hsur i
    have hfail (i : Fin 4) : span ℝ (range (stressCubicColumn W P β mask
        (movingCubicRight piv D R s i ∘ pick) (fourMovingLeftRows W f s x i))) ≠ ⊤ := by
      rw [hrows]
      simpa only [Function.comp_def,hZ] using intrinsic_failure_implies_real_stressCubicColumn_bad W C
        (u i) P β mask (L i) (fun j => Z i (pick j)) (hbad i)
    let v := fun ij : FourCubicIndex r => fourMovingLeftCoordinates W f s x ij.1 ij.2
    have hv (ij : FourCubicIndex r) : v ij = cubicKernelCoordinatesEquiv W (Q ij.1 ij.2) :=
      (cubicKernelCoordinatesEquiv W).symm_apply_eq.mp (hx ij.1 ij.2)
    have hm (ij : FourCubicIndex r) : v ij ∈ G.range := by
      rw [hG,hv]
      exact ⟨Q ij.1 ij.2,(L ij.1 ij.2 : C.ker).property,rfl⟩
    have hvlin : LinearIndependent ℝ v := by
      rw [funext hv]
      exact (hLI.map' C.ker.subtype (LinearMap.ker_eq_bot.mpr C.ker.subtype_injective)).map'
        (cubicKernelCoordinatesEquiv W).toLinearMap (LinearMap.ker_eq_bot.mpr (cubicKernelCoordinatesEquiv W).injective)
    obtain ⟨q,w,hq,hw⟩ := hrec s hs.1 G hρ (actual_section_common_zero W piv D R C s G hG hR) v hm hvlin
    obtain ⟨i,hi'⟩ := hcharts s hs x hel hfail q w hq
    change (s,sharedGrassmannSection ρ (Sum.elim v (complete q (s,w)))) ∈ g i '' V i at hi'
    rw [hw] at hi'
    exact ⟨i,hi'⟩

end ActualAxes

/-- In absolute corank 96 the actual joint image leaves room for the
original marked point as well as the four tangent fibers. -/
theorem actual_varying_four_cubic_96_cost {n p m : ℕ} (hn : 100000 ≤ n) (hp : p ≤ n/20)
    (h : m+4*((n-1)-(3*96+2*p))+4 ≤ 4*(n-1)+n*(n-1)+4*(2*96*96)) :
    m+(n+1+n/20) < n*(n-1)+4*(n-1-96*96) := by omega

section OriginalGraph

variable {ι K H M : Type*} [Fintype ι]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    (axes : (K × H) ≃L[ℝ] M) (coord : (ι → ℝ) ≃L[ℝ] K)

/-- First component in an actual splitting of the measured ambient space,
expressed on the ordered columns used for the common completion. -/
def originalGrassmannProjection : M →L[ℝ] (ι → ℝ) :=
  coord.symm.toContinuousLinearMap.comp ((ContinuousLinearMap.fst ℝ K H).comp axes.symm.toContinuousLinearMap)

/-- Section of the graph of the original measured map, in the same
ambient coordinates in which the common left rows were completed. -/
def originalGrassmannSection (g : K →L[ℝ] H) : (ι → ℝ) →L[ℝ] M :=
  axes.toContinuousLinearMap.comp (((ContinuousLinearMap.id ℝ K).prod g).comp coord.toContinuousLinearMap)

/-- Read the graph slope of an ordered section in the original splitting. -/
def originalGrassmannReadout (G : (ι → ℝ) →L[ℝ] M) : K →L[ℝ] H :=
  (ContinuousLinearMap.snd ℝ K H).comp (axes.symm.toContinuousLinearMap.comp (G.comp coord.symm.toContinuousLinearMap))

theorem originalGrassmannSection_projection (g : K →L[ℝ] H) (z : ι → ℝ) :
    originalGrassmannProjection axes coord (originalGrassmannSection axes coord g z) = z := by
  change coord.symm ((axes.symm (axes (coord z,g (coord z)))).1) = z
  simp

theorem originalGrassmannSection_readout (g : K →L[ℝ] H) :
    originalGrassmannReadout axes coord (originalGrassmannSection axes coord g) = g := by
  ext x
  change (axes.symm (axes (coord (coord.symm x),g (coord (coord.symm x))))).2 = g x
  simp

theorem originalGrassmannReadout_smooth : ContDiff ℝ ∞ (originalGrassmannReadout axes coord) := by
  exact contDiff_const.clm_comp (contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const))

end OriginalGraph

section Fiber

open MeasureTheory
open scoped MeasureTheory

variable {X E J K H : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [Fintype J]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (P : Submodule ℝ X)
    (β : J → P) (mask : J → ℝ) {k : ℕ}
    (piv : Fin 4 → CubicWitnessPivot X ℝ)
    (D : Fin 4 → Submodule ℝ X) (R : (i : Fin 4) → Basis (Fin 96) ℝ (D i))
    (pick : Fin 2 ↪ Fin 96)

local instance variableCubicAtlasFiberHeldFormsAddCommGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

include pick in
/-- Read the original graph and the four directions on the same chart,
then take the actual almost-everywhere four-direction fiber. The
parameter is the slope of the measured kernel in its original splitting. -/
theorem actual_four_cubic_graph_fibers
    {n : ℕ} (hn : finrank ℝ X = n) (hW : finrank ℝ W = n+(n-1)) (hslots : 4*96+k=n)
    (hlarge : 100000 ≤ n) (hP : finrank ℝ P ≤ n/20)
    (axes : (K × H) ≃L[ℝ] EW W) (coord : (Slot 96 k → ℝ) ≃L[ℝ] K)
    (e : (K →L[ℝ] H) ≃L[ℝ] RealChartSpace (n*(n-1)))
    (s₀ : Ax piv D) (C₀ : W →ₗ[ℝ] E) (g₀ : K →L[ℝ] H)
    (hG₀ : (originalGrassmannSection axes coord g₀).range =
      C₀.ker.map (cubicKernelCoordinatesEquiv W).toLinearMap)
    (hR₀ : ∀ i, span ℝ (range (movingCubicRight piv D R s₀ i)) =
      rightAt W C₀ (movingCubicDirection piv D s₀ i))
    (hi₀ : LinearIndependent ℝ (fun j : FourCubicIndex 96 =>
      (W.subtype.flip (movingCubicDirection piv D s₀ j.1)).flip (movingCubicRight piv D R s₀ j.1 j.2)))
    (p b : ℕ) (hgen : ∀ T : Finset J, T.card=p → span ℝ (β '' (T : Set J))=⊤)
    (hbudget : b+p ≤ (Finset.univ.filter (fun j => mask j ≠ 0)).card+1)
    (herase : ∀ T : Finset J, T.card=b → (∀ j ∈ T, mask j ≠ 0) →
      span ℝ (heldCubicSquare W P β mask '' (T : Set J))=⊤) :
    ∃ (U : Set (Ax piv D)) (I : Type) (_ : Countable I) (m : I → ℕ)
      (O : ∀ i, Set (RealChartSpace (m i)))
      (parameter : ∀ i, RealChartSpace (m i) → RealChartSpace (n*(n-1)))
      (directions : ∀ i, RealChartSpace (m i) → Fin 4 → RealRowCoordinates X),
      IsOpen U ∧ s₀ ∈ U ∧
      (∀ i, IsOpen (O i) ∧ ContDiffOn ℝ ∞ (parameter i) (O i) ∧
        ContDiffOn ℝ ∞ (directions i) (O i) ∧
        m i+(n+1+n/20) < n*(n-1)+4*(n-1-96*96)) ∧
      (∀ᵐ a : RealChartSpace (n*(n-1)),
        FourPointFiberRegular m O parameter directions (n-1-96*96) a) ∧
      ∀ s ∈ U, ∀ (C : W →ₗ[ℝ] E) (g : K →L[ℝ] H),
        (originalGrassmannSection axes coord g).range = C.ker.map (cubicKernelCoordinatesEquiv W).toLinearMap →
        (∀ i, span ℝ (range (movingCubicRight piv D R s i)) = rightAt W C (movingCubicDirection piv D s i)) →
        LinearIndependent ℝ (fun j : FourCubicIndex 96 =>
          (W.subtype.flip (movingCubicDirection piv D s j.1)).flip (movingCubicRight piv D R s j.1 j.2)) →
        ∀ L : (i : Fin 4) → Basis (Fin 96) ℝ (leftAt W C (movingCubicDirection piv D s i)),
          LinearIndependent ℝ (fun j : FourCubicIndex 96 => (L j.1 j.2 : C.ker)) →
          (∀ i, Function.Surjective (intrinsicTerminalSchur W P C (movingCubicDirection piv D s i))) →
          (∀ i, allPairsCubicFailure W C (movingCubicDirection piv D s i) (fun j => (β j : X)) mask) →
          ∃ i t, t ∈ O i ∧ parameter i t = e g ∧
            directions i t = fun l => realRowCoordinates X (movingCubicDirection piv D s l) := by
  obtain ⟨U,I,hI,m,O,f,hU,h₀,hf,hcov⟩ := actual_varying_four_cubic_grassmann_charts W P β mask piv D R pick
    hn hW hslots (originalGrassmannProjection axes coord) s₀ C₀ (originalGrassmannSection axes coord g₀)
    (originalGrassmannSection_projection axes coord g₀) hG₀ hR₀ hi₀ p b hgen hbudget herase
  letI : Countable I := hI
  let parameter := fun i t => e (originalGrassmannReadout axes coord (f i t).2)
  let dir := fun s : Ax piv D => fun j => realRowCoordinates X (movingCubicDirection piv D s j)
  let directions := fun i t => dir (f i t).1
  have hd : ContDiff ℝ ∞ dir := contDiff_pi.mpr (movingCubicDirection_smooth piv D)
  have hp (i) : ContDiffOn ℝ ∞ (parameter i) (O i) :=
    (e.contDiff.comp (originalGrassmannReadout_smooth axes coord)).comp_contDiffOn (hf i).2.1.snd
  have hu (i) : ContDiffOn ℝ ∞ (directions i) (O i) := hd.comp_contDiffOn (hf i).2.1.fst
  have hm (i) := actual_varying_four_cubic_96_cost hlarge hP (hf i).2.2
  refine ⟨U,I,hI,m,O,parameter,directions,hU,h₀,fun i => ⟨(hf i).1,hp i,hu i,hm i⟩,?_,?_⟩
  · exact ae_fourPointFiberRegular m O parameter directions (fun i => (Nat.le_add_right _ _).trans_lt (hm i))
      (fun i => (hp i).differentiableOn (by simp)) (fun i => (hu i).differentiableOn (by simp))
  · intro s hs C g hG hR hI L hL hσ hbad
    obtain ⟨i,t,ht,he⟩ := hcov s hs C (originalGrassmannSection axes coord g)
      (originalGrassmannSection_projection axes coord g) hG hR hI L hL hσ hbad
    refine ⟨i,t,ht,?_,?_⟩
    · simp only [parameter,he,originalGrassmannSection_readout]
    · simp only [directions,he,dir]

end Fiber

end CriticalEmbedding.SignedPencils.P03
