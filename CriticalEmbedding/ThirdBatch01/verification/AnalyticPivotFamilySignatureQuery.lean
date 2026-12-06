module

import CriticalEmbedding.ThirdBatch01.MovingRegisterAnalyticPivot
import Mathlib.Analysis.Calculus.ContDiff.Comp

open CriticalEmbedding.ThirdBatch01 Matrix Set
open scoped ContDiff Matrix.Norms.Frobenius

private theorem analyticPivotFamilyAudit {P M N : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [Fintype M] [Fintype N] [DecidableEq M] {r : ℕ}
    (i : Fin r ↪ M) (j : Fin r ↪ N)
    (O : Set P) (hO : IsOpen O)
    (A : P → Matrix M N ℂ) (hA : ContDiffOn ℝ ∞ A O) :
    let S := selfAdjointMatricesSubmodule (1 : Matrix M M ℂ)
    let T := selfAdjointMatricesSubmodule (1 : Matrix (Fin r) (Fin r) ℂ)
    let E := (1 : Matrix M M ℂ).submatrix (Equiv.refl M) i
    let Z := LinearMap.ker ((registerFormPullback E).domRestrict S)
    let C := fun p : P => (A p).submatrix id j
    let L := fun p : P => ((A p).submatrix i j)⁻¹ * E.transpose
    let U := {x : P × S | x.1 ∈ O ∧ ((A x.1).submatrix i j).det ≠ 0}
    let V := {w : P × Z × T | w.1 ∈ O ∧ ((A w.1).submatrix i j).det ≠ 0}
    ∃ e : OpenPartialHomeomorph (P × S) (P × Z × T),
      e.source = U ∧ e.target = V ∧
      ContDiffOn ℝ ∞ e (O ×ˢ univ) ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ x : P × S,
        (e x).1 = x.1 ∧
        ((e x).2.1.val : Matrix M M ℂ) =
          x.2.val - registerFormPullback E.transpose (registerFormPullback E x.2.val) ∧
        (e x).2.2.val = registerFormPullback (C x.1) x.2.val) ∧
      (∀ w ∈ V,
        (e.symm w).1 = w.1 ∧
        (e.symm w).2.val = w.2.1.val.val +
          registerFormPullback (L w.1)
            (w.2.2.val - registerFormPullback (C w.1) w.2.1.val.val)) ∧
      ∀ k : ℕ, e '' {x : P × S | x ∈ U ∧ (A x.1).rank = r ∧
        (registerFormPullback (A x.1) x.2.val).rank ≤ k} =
        {w : P × Z × T | w ∈ V ∧ (A w.1).rank = r ∧ w.2.2.val.rank ≤ k}
  := by
  intro S T E Z C L U V
  obtain ⟨e, heS, heT, heAn, hiAn, hread, hinv, hbad⟩ :=
    registerRestrictionAnalyticPivotChart (𝕜 := ℂ) i j
  let s := fun x : P × S => (A x.1, x.2)
  let t := fun w : P × Z × T => (A w.1, w.2)
  let forward := fun x : P × S => (x.1, (e (s x)).2)
  let back := fun w : P × Z × T => (w.1, (e.symm (t w)).2)
  have hsSmooth : ContDiffOn ℝ ∞ s (O ×ˢ univ) := by
    have h : ContDiffOn ℝ ∞ (fun x : P × S => A x.1) (O ×ˢ univ) :=
      hA.comp contDiffOn_fst (fun _ hx => hx.1)
    exact h.prodMk contDiffOn_snd
  have htSmooth : ContDiffOn ℝ ∞ t (O ×ˢ univ) := by
    have h : ContDiffOn ℝ ∞ (fun w : P × Z × T => A w.1) (O ×ˢ univ) :=
      hA.comp contDiffOn_fst (fun _ hw => hw.1)
    exact h.prodMk contDiffOn_snd
  have hsource : U = (O ×ˢ univ) ∩ s ⁻¹' e.source := by
    rw [heS]
    apply Set.ext
    intro x
    exact ⟨fun h => ⟨⟨h.1, trivial⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  have htarget : V = (O ×ˢ univ) ∩ t ⁻¹' e.target := by
    rw [heT]
    apply Set.ext
    intro w
    exact ⟨fun h => ⟨⟨h.1, trivial⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  have hUopen : IsOpen U := by
    rw [hsource]
    exact hsSmooth.continuousOn.isOpen_inter_preimage (hO.prod isOpen_univ) e.open_source
  have hVopen : IsOpen V := by
    rw [htarget]
    exact htSmooth.continuousOn.isOpen_inter_preimage (hO.prod isOpen_univ) e.open_target
  have hsMap : MapsTo s U e.source := fun x hx => by
    rw [heS]
    exact hx.2
  have htMap : MapsTo t V e.target := fun w hw => by
    rw [heT]
    exact hw.2
  have hforward (x : P × S) : t (forward x) = e (s x) :=
    Prod.ext (hread (s x)).1.symm rfl
  have hback (w : P × Z × T) (hw : w ∈ V) : s (back w) = e.symm (t w) :=
    Prod.ext (hinv (t w) hw.2).1.symm rfl
  have hleft (x : P × S) (hx : x ∈ U) : back (forward x) = x := by
    refine Prod.ext rfl ?_
    change (e.symm (t (forward x))).2 = x.2
    rw [hforward x]
    exact congrArg Prod.snd (e.left_inv (hsMap hx))
  have hright (w : P × Z × T) (hw : w ∈ V) : forward (back w) = w := by
    refine Prod.ext rfl ?_
    change (e (s (back w))).2 = w.2
    rw [hback w hw]
    exact congrArg Prod.snd (e.right_inv (htMap hw))
  have eReal : AnalyticOnNhd ℝ e univ := heAn.restrictScalars (𝕜 := ℝ)
  have eiReal : AnalyticOnNhd ℝ e.symm e.target := by
    rw [heT]
    exact hiAn.restrictScalars (𝕜 := ℝ)
  have smoothOnOpen {X Y : Type _}
      [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      {D : Set X} {g : X → Y} (h : AnalyticOnNhd ℝ g D) (ho : IsOpen D) :
      ContDiffOn ℝ ∞ g D := h.contDiffOn ho.uniqueDiffOn
  have hforwardSmooth : ContDiffOn ℝ ∞ forward (O ×ˢ univ) :=
    contDiffOn_fst.prodMk ((eReal.contDiff.comp_contDiffOn hsSmooth).snd)
  have hbackSmooth : ContDiffOn ℝ ∞ back V := by
    have htV : ContDiffOn ℝ ∞ t V := htSmooth.mono (fun _ hw => ⟨hw.1, trivial⟩)
    exact contDiffOn_fst.prodMk (((smoothOnOpen eiReal e.open_target).comp htV htMap).snd)
  let chart : OpenPartialHomeomorph (P × S) (P × Z × T) := {
    toFun := forward
    invFun := back
    source := U
    target := V
    map_source' := fun _ hx => hx
    map_target' := fun _ hw => hw
    left_inv' := hleft
    right_inv' := hright
    open_source := hUopen
    open_target := hVopen
    continuousOn_toFun := hforwardSmooth.continuousOn.mono (fun _ hx => ⟨hx.1, trivial⟩)
    continuousOn_invFun := hbackSmooth.continuousOn }
  refine ⟨chart, rfl, rfl, hforwardSmooth, hbackSmooth, ?_, ?_, ?_⟩
  · exact fun x => ⟨rfl, (hread (s x)).2⟩
  · exact fun w hw => ⟨rfl, (hinv (t w) hw.2).2⟩
  · let badS (k : ℕ) : Set (Matrix M N ℂ × S) := {y |
      (y.1.submatrix i j).det ≠ 0 ∧ y.1.rank = r ∧ (registerFormPullback y.1 y.2.val).rank ≤ k}
    let badT (k : ℕ) : Set (Matrix M N ℂ × Z × T) := {y |
      (y.1.submatrix i j).det ≠ 0 ∧ y.1.rank = r ∧ y.2.2.val.rank ≤ k}
    have hbadMap (k : ℕ) : e '' badS k = badT k := hbad k
    intro k
    apply Set.ext
    intro w
    constructor
    · rintro ⟨x, ⟨hx, hr, hk⟩, rfl⟩
      have hsBad : s x ∈ badS k := ⟨hx.2, hr, hk⟩
      have htBad : e (s x) ∈ badT k := by
        rw [← hbadMap k]
        exact ⟨s x, hsBad, rfl⟩
      exact ⟨hx, hr, htBad.2.2⟩
    · rintro ⟨hw, hr, hk⟩
      have htBad : t w ∈ e '' badS k := by
        rw [hbadMap k]
        exact ⟨hw.2, hr, hk⟩
      obtain ⟨⟨a, Q⟩, hq, heq⟩ := htBad
      have ha : a = A w.1 := (hread (a, Q)).1.symm.trans (congrArg Prod.fst heq)
      subst a
      exact ⟨(w.1, Q), ⟨hw, hr, hq.2.2⟩,
        Prod.ext rfl (congrArg (fun y : Matrix M N ℂ × Z × T => y.2) heq)⟩


set_option pp.universes true
set_option pp.explicit false
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @analyticPivotFamilyAudit

set_option pp.universes false in
#print axioms analyticPivotFamilyAudit
