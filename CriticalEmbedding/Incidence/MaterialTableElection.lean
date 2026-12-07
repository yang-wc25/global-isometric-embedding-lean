import CriticalEmbedding.Incidence.AffineLargeSupportM1

/-!
# Exhaust the true large supports and projective charts of a material table

A single named inventory is used before the support, coefficient pivot,
and two nuisance vectors are known. For each sublist of ordinary names,
the material inputs for all remaining rows are recovered by coordinate
restriction from its ancillary jet. The one affine family then excludes
all choices of the row coefficients and both nuisance vectors at once.
-/

noncomputable section

namespace CriticalEmbedding.Incidence.LargeSupport

open Set MeasureTheory Manifold CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {n p q k m f : ℕ} {E Y N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [Fintype N]

/-- Material inputs at a point, angle and pulse. The public Hessians and
every nonordinary row can read all scalar values. Their first-order inputs
are restricted to the names outside the ordinary inventory. -/
structure NamedMaterialFamily (n q k m : ℕ) (E N Y : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype N] [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  unrelated : Finset (Fin q)
  names : unrelated ↪ N
  basis : Module.Basis (Fin n) ℝ E
  host : Set Y
  hostOpen : IsOpen host
  foot : Y → E
  footSmooth : ContDiffOn ℝ ∞ foot host
  D : Y → Fin q → ℝ
  DSmooth : ContDiffOn ℝ ∞ D host
  C : Matrix (Fin k) (Fin m) ℝ
  other : Y × Companion names E → {i : Fin q // i ∉ unrelated} → Fin n → ℝ
  H : Y × Companion names E → Fin 2 → Fin k → Fin n → Fin n → ℝ
  otherSmooth : ContDiffOn ℝ ∞ other (host ×ˢ univ)
  HSmooth : ContDiffOn ℝ ∞ H (host ×ˢ univ)

namespace NamedMaterialFamily

variable (F : NamedMaterialFamily n (f+1) k m E N Y)

/-- A complete projective mark. The material variables in Y include any
active angles and the pulse; the nuisance vectors are free. -/
abbrev ProjectiveMark (Y : Type*) (f m : ℕ) := Y × (Fin f → ℝ) × (Fin 2 → Fin m → ℝ)

abbrev Support (U : Finset (Fin (f+1))) (n : ℕ) := {s : Finset (Fin (f+1)) // s ⊆ U ∧ s.card = 2*n}

def selectedNames (s : Support F.unrelated n) : s.val ↪ N :=
  (show s.val ↪ F.unrelated from
    ⟨fun i => ⟨i.val,s.property.1 i.property⟩,fun _ _ h => Subtype.ext (congrArg (fun j : F.unrelated => (j.val : Fin (f+1))) h)⟩).trans F.names

private theorem selectedName_not_other (s : Support F.unrelated n) (i : {a : N // a ∉ Set.range F.names}) :
    i.val ∉ Set.range (F.selectedNames s) := by
  rintro ⟨j,h⟩
  exact i.property ⟨⟨j.val,s.property.1 j.property⟩,h⟩

private theorem name_outside_support (s : Support F.unrelated n) (i : F.unrelated) (hi : i.val ∉ s.val) :
    F.names i ∉ Set.range (F.selectedNames s) := by
  rintro ⟨j,h⟩
  have h' : F.names (⟨j.val,s.property.1 j.property⟩ : F.unrelated) = F.names i := h
  have hv := congrArg Subtype.val (F.names.injective h')
  exact hi (hv ▸ j.property)

/-- Forget the firsts belonging to unrelated names outside the selected
sublist, retaining exactly the underlying input of all special rows. -/
def restrictCompanion (s : Support F.unrelated n) : Companion (F.selectedNames s) E →L[ℝ] Companion F.names E :=
  (ContinuousLinearMap.fst ℝ _ _).prod (ContinuousLinearMap.pi fun i =>
    (ContinuousLinearMap.proj (⟨i.val,F.selectedName_not_other s i⟩ : {j // j ∉ Set.range (F.selectedNames s)})).comp
      (ContinuousLinearMap.snd ℝ _ _))

@[simp] theorem restrictCompanion_read (s : Support F.unrelated n) (z : ScalarJets N E) :
    F.restrictCompanion s (companionRead (F.selectedNames s) z) = companionRead F.names z := rfl

def ordinaryOutside (s : Support F.unrelated n) (i : F.unrelated) (hi : i.val ∉ s.val) :
    Companion (F.selectedNames s) E →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun j => (ContinuousLinearMap.apply ℝ ℝ (F.basis j)).comp
    ((ContinuousLinearMap.proj (⟨F.names i,F.name_outside_support s i hi⟩ : {j // j ∉ Set.range (F.selectedNames s)})).comp
      (ContinuousLinearMap.snd ℝ _ _))

@[simp] theorem ordinaryOutside_read (s : Support F.unrelated n) (i : F.unrelated) (hi : i.val ∉ s.val)
    (z : ScalarJets N E) :
    F.ordinaryOutside s i hi (companionRead (F.selectedNames s) z) = ordinaryRead F.basis F.names z i := rfl

/-- Original whole first table, before the support is specified. -/
def firsts (y : Y) (z : ScalarJets N E) (i : Fin (f+1)) : Fin n → ℝ :=
  if hi : i ∈ F.unrelated then ordinaryRead F.basis F.names z ⟨i,hi⟩
  else F.other (y,companionRead F.names z) ⟨i,hi⟩

/-- Actual full-material equation with q row coefficients, no normalization
and completely arbitrary nuisance vectors. -/
def test (y : Y) (z : ScalarJets N E) (t : Fin (f+1) → ℝ) (v : Fin 2 → Fin m → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  materialM1 (F.firsts y z) (F.H (y,companionRead F.names z)) F.C (F.D y) t v

def supportHost : Set (ProjectiveMark Y f m) := F.host ×ˢ univ

private def inputProjection (s : Support F.unrelated n) :
    ProjectiveMark Y f m × Companion (F.selectedNames s) E →L[ℝ] Y × Companion F.names E :=
  ((ContinuousLinearMap.fst ℝ Y _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    ((F.restrictCompanion s).comp (ContinuousLinearMap.snd ℝ _ _))

def complementFirst (s : Support F.unrelated n) (z : ProjectiveMark Y f m × Companion (F.selectedNames s) E)
    (i : {i : Fin (f+1) // i ∉ s.val}) : Fin n → ℝ :=
  if hi : i.val ∈ F.unrelated then F.ordinaryOutside s ⟨i.val,hi⟩ i.property z.2
  else F.other (F.inputProjection s z) ⟨i.val,hi⟩

private theorem input_maps (s : Support F.unrelated n) : MapsTo (F.inputProjection s)
    (F.supportHost ×ˢ univ) (F.host ×ˢ univ) := fun _ hz => ⟨hz.1.1,mem_univ _⟩

private theorem complementFirst_smooth (s : Support F.unrelated n) :
    ContDiffOn ℝ ∞ (F.complementFirst s) (F.supportHost ×ˢ univ) := by
  apply contDiffOn_pi.mpr
  intro i
  by_cases hi : i.val ∈ F.unrelated
  · simpa only [complementFirst,dif_pos hi,Function.comp_def] using
      ((F.ordinaryOutside s ⟨i.val,hi⟩ i.property).contDiff.comp contDiff_snd).contDiffOn
  · simpa only [complementFirst,dif_neg hi,Function.comp_def] using
      ((contDiffOn_pi.mp F.otherSmooth) (⟨i.val,hi⟩ : {i : Fin (f+1) // i ∉ F.unrelated})).comp
        (F.inputProjection s).contDiff.contDiffOn (F.input_maps s)

private theorem normalized_smooth (pivot : Fin (f+1)) :
    ContDiff ℝ ∞ (fun x : ProjectiveMark Y f m => (pivot.insertNth (1 : ℝ) x.2.1 : Fin (f+1) → ℝ)) := by
  apply contDiff_pi.mpr
  intro i
  rcases pivot.eq_self_or_eq_succAbove i with rfl | ⟨j,rfl⟩
  · simp only [Fin.insertNth_apply_same]; exact contDiff_const
  · simp only [Fin.insertNth_apply_succAbove]; fun_prop

/-- The support chart built from the same material family by coordinate
restriction. No new fields depend on the support or on the pivot. -/
def supportChart (s : Support F.unrelated n) (pivot : Fin (f+1)) :
    MaterialSupportChart n (f+1) k m E N (ProjectiveMark Y f m) where
  selected := s.val
  card := s.property.2
  names := F.selectedNames s
  basis := F.basis
  host := F.supportHost
  hostOpen := F.hostOpen.prod isOpen_univ
  foot := fun x => F.foot x.1
  footSmooth := F.footSmooth.comp contDiff_fst.contDiffOn (fun _ hx => hx.1)
  D := fun x => F.D x.1
  t := fun x => pivot.insertNth 1 x.2.1
  v := fun x => x.2.2
  C := F.C
  other := F.complementFirst s
  H := fun z => F.H (F.inputProjection s z)
  DSmooth := F.DSmooth.comp contDiff_fst.contDiffOn (fun _ hx => hx.1)
  tSmooth := (normalized_smooth pivot).contDiffOn
  vSmooth := (contDiff_snd.comp contDiff_snd).contDiffOn
  otherSmooth := F.complementFirst_smooth s
  HSmooth := F.HSmooth.comp (F.inputProjection s).contDiff.contDiffOn (F.input_maps s)

theorem support_firsts (s : Support F.unrelated n) (x : ProjectiveMark Y f m) (z : ScalarJets N E) :
    assembledFirst s.val F.basis (F.selectedNames s) (F.complementFirst s) (x,z) = F.firsts x.1 z := by
  funext i
  by_cases hs : i ∈ s.val
  · have hu := s.property.1 hs
    simp only [assembledFirst,hs,dif_pos,firsts,hu]
    rfl
  · by_cases hu : i ∈ F.unrelated
    · simp only [assembledFirst,dif_neg hs,complementFirst,dif_pos hu,ordinaryOutside_read,firsts]
    · simp only [assembledFirst,dif_neg hs,complementFirst,dif_neg hu,firsts]
      rfl

theorem support_test (s : Support F.unrelated n) (pivot : Fin (f+1)) (x : ProjectiveMark Y f m) (z : ScalarJets N E) :
    (F.supportChart s pivot).test (x,z) = F.test x.1 z (pivot.insertNth 1 x.2.1) x.2.2 := by
  change materialM1 (assembledFirst s.val F.basis (F.selectedNames s) (F.complementFirst s) (x,z)) _ _ _ _ _ = _
  rw [F.support_firsts]
  rfl

/-- Cardinal counting uses the actual nonzero weighted coefficients and
discards the conditioned names before choosing the 2n retained firsts. -/
theorem support_of_large (w : Fin (f+1) → ℝ) (conditioned : Finset (Fin (f+1)))
    (hfee : conditioned.card ≤ n) (hlarge : 3*n < unrelatedCount F.unrelated w) :
    ∃ s : Support F.unrelated n, ∀ i ∈ s.val, w i ≠ 0 ∧ i ∉ conditioned := by
  classical
  let Z := F.unrelated.filter fun i => w i ≠ 0
  have hin : Z ⊆ (Z \ conditioned) ∪ conditioned := by
    intro i hi
    by_cases h : i ∈ conditioned
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,h⟩)
  have hc := (Finset.card_le_card hin).trans (Finset.card_union_le _ _)
  change 3*n < Z.card at hlarge
  obtain ⟨s,hs,hn⟩ := Finset.exists_subset_card_eq (show 2*n ≤ (Z \ conditioned).card by omega)
  refine ⟨⟨s,fun i hi => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hs hi)).1).1,hn⟩,?_⟩
  exact fun i hi => ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp (hs hi)).1).2,(Finset.mem_sdiff.mp (hs hi)).2⟩

variable {H₀ M : Type*} [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H₀ M] [T2Space M] [IsManifold I ∞ M]

/-- All long-support M1 incidences for the original whole table are
eliminated on the same raw fields. The index of the support/pivot union
is finite, and no covering or spanning certificate is supplied. -/
theorem ae_no_large_material_null (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ i)) (c : M)
    (hfoot : MapsTo F.foot F.host (extChartAt I c).target) (hn : 0 < n)
    (hdim : Module.finrank ℝ Y + f + 2*m < (n+1).choose 2) :
    ∀ᵐ u ∂(volume : Measure (Fin p → ℝ)), ∀ y ∈ F.host, ∀ (t : Fin (f+1) → ℝ),
      3*n < unrelatedCount F.unrelated (fun i => F.D y i*t i) →
      ∀ v : Fin 2 → Fin m → ℝ, F.test y (markedAffineAtlasJets A coords f₀ c F.foot (u,y)) t v ≠ 0 := by
  classical
  let K := Support F.unrelated n × Fin (f+1)
  let S (j : K) := F.supportChart j.1 j.2
  have hdim' : Module.finrank ℝ (ProjectiveMark Y f m) < (n+1).choose 2 := by
    have he : Module.finrank ℝ (ProjectiveMark Y f m) = Module.finrank ℝ Y + f + 2*m := by
      have h₂ : Module.finrank ℝ (Fin 2 → Fin m → ℝ) = 2*m := by
        rw [Module.finrank_pi_fintype]
        simp [Module.finrank_fin_fun,two_mul]
      simp only [ProjectiveMark,Module.finrank_prod,Module.finrank_fin_fun,h₂]
      omega
    rwa [he]
  have common := (elect_material_support_charts A coords f₀ hf (fun _ : K => c) S hn
    (fun _ _ hx => hfoot hx.1) (fun _ => hdim')).1
  filter_upwards [common] with u hu
  intro y hy t hlarge v hnull
  let field := markedAffineAtlasJets A coords f₀ c F.foot (u,y)
  have ht : t ≠ 0 := by
    rintro rfl
    simp [unrelatedCount] at hlarge
  obtain ⟨pivot,coef,v',hzero,hsupp⟩ := exists_normalized_M1_null (F.firsts y field)
    (F.H (y,companionRead F.names field)) F.C (F.D y) t v F.unrelated ht hnull
  obtain ⟨s,hs⟩ := F.support_of_large (fun i => F.D y i*(pivot.insertNth 1 coef : Fin (f+1) → ℝ) i) ∅ (by simp) (by rw [hsupp]; exact hlarge)
  let x : ProjectiveMark Y f m := (y,coef,v')
  have host : x ∈ (S (s,pivot)).host := ⟨hy,mem_univ _⟩
  have active : (S (s,pivot)).active x := fun j => (hs j.val j.property).1
  apply hu (s,pivot) x host active
  change (F.supportChart s pivot).test (x,field) = 0
  rw [F.support_test]
  exact hzero

end NamedMaterialFamily

namespace FundedMaterial

open MasterGroup

variable {L O Q T : Type*} [Fintype L] [Fintype O] [Fintype Q] [Fintype T]

/-- Joint elementary register, with U for the truly isolated ordinary
names and O for all remaining old and fallback elementary inputs. -/
def fullFrame {U G Q T : Type*} (ord : U → Fin n → ℝ)
    (other : Fin n → FullVertex O G Q T → ℝ) : Matrix (Fin n) (FullVertex (U ⊕ O) G Q T) ℝ :=
  Matrix.of fun j => Sum.elim (Sum.elim (fun u => ord u j) (fun o => other j (.inl o)))
    (fun r => other j (.inr r))

def oldFirst {U : Type*} (old : L → O → ℝ) : U ⊕ L → U ⊕ O → ℝ :=
  Sum.elim (fun u => Sum.elim (fun u' => if u = u' then 1 else 0) (fun _ => 0))
    (fun l => Sum.elim (fun _ => 0) (old l))

def fallbackFirst {U : Type*} (fb : Fin 2 → PaidName Q T → O → ℝ) (a : Fin 2) (j : PaidName Q T) : U ⊕ O → ℝ :=
  Sum.elim (fun _ => 0) (fb a j)

/-- Literal pullback of an ordinary named row on its own genuine scalar. -/
theorem pull_ordinary {U G : Type*} [Fintype U] [Fintype G] (ord : U → Fin n → ℝ) (A : Fin n → FullVertex O G Q T → ℝ)
    (layout : Fin 2 → Layout G Q T) (enabled : Fin 2 → Prop) (old : L → O → ℝ) (fb : Fin 2 → PaidName Q T → O → ℝ)
    (u : U) : (fullFrame ord A).mulVec (tableFirst layout enabled (oldFirst old) (fallbackFirst fb) (.inl (.inl u))) = ord u := by
  funext j
  simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,fullFrame,tableFirst,oldFirst,mul_ite]

/-- Restricting an old-special or funding name to the complementary list
deletes only zero coefficients of that same formal scalar first. -/
theorem pull_other {U G : Type*} [Fintype U] [Fintype G] (ord : U → Fin n → ℝ) (A : Fin n → FullVertex O G Q T → ℝ)
    (layout : Fin 2 → Layout G Q T) (enabled : Fin 2 → Prop) (old : L → O → ℝ) (fb : Fin 2 → PaidName Q T → O → ℝ)
    (s : FullName (U ⊕ L) Q T) (hs : ∀ u : U, s ≠ .inl (.inl u)) :
    (fullFrame ord A).mulVec (tableFirst layout enabled (oldFirst old) (fallbackFirst fb) s) =
      (Matrix.of A).mulVec (tableFirst layout enabled (Sum.elim (fun _ : U => 0) old) fb s) := by
  rcases s with (u | l) | ⟨a,p⟩
  · exact (hs u rfl).elim
  · funext j
    simp [Matrix.mulVec,dotProduct,fullFrame,tableFirst,oldFirst,Fintype.sum_sum_type]
  · funext j
    by_cases ha : enabled a <;>
      simp [Matrix.mulVec,dotProduct,fullFrame,tableFirst,fallbackFirst,Fintype.sum_sum_type,ha]

private theorem master_left_old {G : Type*} (θ φ : Fin 2 → G → ℝ) (a : Fin 2) (g : G)
    (o : O) (s : FullVertex O G Q T) : tableHessian θ φ a g (.inl o) s = 0 := rfl

private theorem master_right_old {G : Type*} (θ φ : Fin 2 → G → ℝ) (a : Fin 2) (g : G)
    (s : FullVertex O G Q T) (o : O) : tableHessian θ φ a g s (.inl o) = 0 := by
  rcases s with i | ⟨b,j | ⟨h,v⟩⟩ <;> rfl

private theorem master_bank_entries {G U : Type*} (θ φ : Fin 2 → G → ℝ) (a : Fin 2) (g : G)
    (s t : Fin 2 × Vertices G Q T) :
    tableHessian (O := U ⊕ O) θ φ a g (.inr s) (.inr t) =
    tableHessian (O := O) θ φ a g (.inr s) (.inr t) := by
  rcases s with ⟨b,i | ⟨h,v⟩⟩ <;> rcases t with ⟨b',j | ⟨h',w⟩⟩ <;> rfl

/-- Each material public Hessian uses the same two true public
differentials from the original elementary register at the given point. -/
theorem pull_hessian {U G : Type*} [Fintype U] [Fintype G] (ord : U → Fin n → ℝ)
    (A : Fin n → FullVertex O G Q T → ℝ) (a : Fin 2) (g : G) (θ φ : Fin 2 → G → ℝ) :
    evaluate (fullFrame ord A) (tableHessian θ φ a g) = evaluate (Matrix.of A) (tableHessian θ φ a g) := by
  ext i j
  simp [evaluate,Matrix.mul_apply,Matrix.transpose_apply,fullFrame,master_left_old,master_right_old,master_bank_entries,Fintype.sum_sum_type,
    Finset.sum_add_distrib]

/-- Substitution commutes with a genuine square, including when its
formal first is a shifted or summed elementary reading. -/
theorem evaluate_square {V : Type*} [Fintype V] (P : Matrix (Fin n) V ℝ) (r : V → ℝ) :
    evaluate P (Funded.covectorSquare r) = Funded.covectorSquare (P.mulVec r) := by
  change P * Matrix.vecMulVec r r * P.transpose = Matrix.vecMulVec (P.mulVec r) (P.mulVec r)
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.vecMul_transpose]

/-- The polynomial used in the election is the substitution of the full
formal equation for every pair of nuisance vectors. -/
theorem evaluate_M1 {V : Type*} [Fintype V] (P : Matrix (Fin n) V ℝ) (r : Fin q → V → ℝ)
    (H : Fin 2 → Fin k → Matrix V V ℝ) (C : Matrix (Fin k) (Fin m) ℝ) (D t : Fin q → ℝ) (v : Fin 2 → Fin m → ℝ) :
    evaluate P (combination (fun i => Funded.covectorSquare (r i)) (fun i => D i*t i) +
      ∑ a, combination (H a) (C.mulVec (v a))) =
      materialM1 (fun i => P.mulVec (r i)) (fun a g => evaluate P (H a g)) C D t v := by
  let ev : Matrix V V ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ := {
    toFun := evaluate P
    map_add' := fun x y => by simp [evaluate,Matrix.mul_add,Matrix.add_mul]
    map_smul' := fun c x => by simp [evaluate,Matrix.mul_smul,Matrix.smul_mul] }
  change ev _ = _
  simp only [materialM1,combination,map_add,map_sum,map_smul]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => congrArg ((D i*t i) • ·) (evaluate_square P (r i)))

/-- Physical inputs of a funded layout on a material/angle/pulse chart.
Auxiliary elementary readings and phases are functions of the same raw
scalar inventory, with every unrelated first removed. -/
structure Inputs (n f m : ℕ) (E N Y L O Q T : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype N] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype O] [Fintype Q] [Fintype T] where
  U : Finset (Fin (f+1))
  raw : U ↪ N
  basis : Module.Basis (Fin n) ℝ E
  name : Fin (f+1) ≃ FullName (U ⊕ L) Q T
  ordinaryName : ∀ j : U, name j.val = .inl (.inl j)
  layout : Fin 2 → Layout (Fin (m+12)) Q T
  enabled : Fin 2 → Prop
  old : L → O → ℝ
  fallback : Fin 2 → PaidName Q T → O → ℝ
  host : Set Y
  hostOpen : IsOpen host
  foot : Y → E
  footSmooth : ContDiffOn ℝ ∞ foot host
  D : Y → Fin (f+1) → ℝ
  DSmooth : ContDiffOn ℝ ∞ D host
  C : Matrix (Fin (m+12)) (Fin m) ℝ
  A : Y × Companion raw E → Fin n → FullVertex O (Fin (m+12)) Q T → ℝ
  angle₁ : Y × Companion raw E → Fin 2 → Fin (m+12) → ℝ
  angle₂ : Y × Companion raw E → Fin 2 → Fin (m+12) → ℝ
  ASmooth : ContDiffOn ℝ ∞ A (host ×ˢ univ)
  angle₁Smooth : ContDiffOn ℝ ∞ angle₁ (host ×ˢ univ)
  angle₂Smooth : ContDiffOn ℝ ∞ angle₂ (host ×ˢ univ)

namespace Inputs

variable (G : Inputs n f m E N Y L O Q T)

def otherFirst (z : Y × Companion G.raw E) (i : {i : Fin (f+1) // i ∉ G.U}) : Fin n → ℝ :=
  (Matrix.of (G.A z)).mulVec (tableFirst G.layout G.enabled (Sum.elim (fun _ : G.U => 0) G.old) G.fallback (G.name i.val))

private theorem otherFirst_smooth : ContDiffOn ℝ ∞ G.otherFirst (G.host ×ˢ univ) := by
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  apply ContDiffOn.sum
  intro v _
  exact ((contDiffOn_pi.mp ((contDiffOn_pi.mp G.ASmooth) j)) v).mul contDiffOn_const

def measuredHessian (z : Y × Companion G.raw E) (a : Fin 2) (g : Fin (m+12)) (i j : Fin n) : ℝ :=
  evaluate (Matrix.of (G.A z)) (tableHessian (G.angle₁ z) (G.angle₂ z) a g) i j

private theorem formalHessian_entry_smooth (a : Fin 2) (g : Fin (m+12)) (s t : FullVertex O (Fin (m+12)) Q T) :
    ContDiffOn ℝ ∞ (fun z => tableHessian (G.angle₁ z) (G.angle₂ z) a g s t) (G.host ×ˢ univ) := by
  rcases s with o | ⟨b,p | ⟨i,u⟩⟩ <;> rcases t with o' | ⟨b',p' | ⟨j,v⟩⟩ <;> try exact contDiffOn_const
  by_cases hc : b = a ∧ b' = a ∧ i = g ∧ j = g
  · simp only [tableHessian,if_pos hc,primaryHessian]
    have h₁ := (contDiffOn_pi.mp ((contDiffOn_pi.mp G.angle₁Smooth) a)) g
    have h₂ := (contDiffOn_pi.mp ((contDiffOn_pi.mp G.angle₂Smooth) a)) g
    have hc₀ := (h₁.add h₂).cos.neg
    split_ifs <;> first | exact hc₀.sub h₁.cos | exact hc₀.sub h₂.cos | exact hc₀.sub contDiffOn_const
  · simpa only [tableHessian,if_neg hc] using (contDiffOn_const (c := (0:ℝ)) :
      ContDiffOn ℝ ∞ (fun _ : Y × Companion G.raw E => (0:ℝ)) (G.host ×ˢ univ))

private theorem measuredHessian_smooth : ContDiffOn ℝ ∞ G.measuredHessian (G.host ×ˢ univ) := by
  apply contDiffOn_pi.mpr
  intro a
  apply contDiffOn_pi.mpr
  intro g
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  simp only [measuredHessian,evaluate,Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply]
  apply ContDiffOn.sum
  intro w _
  apply ContDiffOn.mul _ ((contDiffOn_pi.mp ((contDiffOn_pi.mp G.ASmooth) j)) w)
  apply ContDiffOn.sum
  intro v _
  exact ((contDiffOn_pi.mp ((contDiffOn_pi.mp G.ASmooth) i)) v).mul (G.formalHessian_entry_smooth a g v w)

def family : NamedMaterialFamily n (f+1) (m+12) m E N Y where
  unrelated := G.U
  names := G.raw
  basis := G.basis
  host := G.host
  hostOpen := G.hostOpen
  foot := G.foot
  footSmooth := G.footSmooth
  D := G.D
  DSmooth := G.DSmooth
  C := G.C
  other := G.otherFirst
  otherSmooth := G.otherFirst_smooth
  H := G.measuredHessian
  HSmooth := G.measuredHessian_smooth

def frame (y : Y) (z : ScalarJets N E) : Matrix (Fin n) (FullVertex (G.U ⊕ O) (Fin (m+12)) Q T) ℝ :=
  fullFrame (ordinaryRead G.basis G.raw z) (G.A (y,companionRead G.raw z))

def rowFirst (i : Fin (f+1)) : FullVertex (G.U ⊕ O) (Fin (m+12)) Q T → ℝ :=
  tableFirst G.layout G.enabled (oldFirst G.old) (fallbackFirst G.fallback) (G.name i)

def publicBlocks (y : Y) (z : ScalarJets N E) (a : Fin 2) (g : Fin (m+12)) :
    Matrix (FullVertex (G.U ⊕ O) (Fin (m+12)) Q T) (FullVertex (G.U ⊕ O) (Fin (m+12)) Q T) ℝ :=
  tableHessian (G.angle₁ (y,companionRead G.raw z)) (G.angle₂ (y,companionRead G.raw z)) a g

theorem first_eq (y : Y) (z : ScalarJets N E) (i : Fin (f+1)) :
    (G.frame y z).mulVec (G.rowFirst i) = G.family.firsts y z i := by
  change (G.frame y z).mulVec (G.rowFirst i) =
    (if h : i ∈ G.U then ordinaryRead G.basis G.raw z ⟨i,h⟩ else G.otherFirst (y,companionRead G.raw z) ⟨i,h⟩)
  by_cases hi : i ∈ G.U
  · rw [dif_pos hi]
    unfold rowFirst
    rw [G.ordinaryName (⟨i,hi⟩ : G.U)]
    exact pull_ordinary (ordinaryRead G.basis G.raw z) (G.A (y,companionRead G.raw z))
      G.layout G.enabled G.old G.fallback (⟨i,hi⟩ : G.U)
  · have hsid (u : G.U) : G.name i ≠ .inl (.inl u) := by
      intro h
      apply hi
      rw [G.name.injective (h.trans (G.ordinaryName u).symm)]
      exact u.property
    rw [dif_neg hi]
    exact pull_other (ordinaryRead G.basis G.raw z) (G.A (y,companionRead G.raw z))
      G.layout G.enabled G.old G.fallback (G.name i) hsid

theorem test_eq (y : Y) (z : ScalarJets N E) (t : Fin (f+1) → ℝ) (v : Fin 2 → Fin m → ℝ) :
    evaluate (G.frame y z) (combination (fun i => Funded.covectorSquare (G.rowFirst i)) (fun i => G.D y i*t i) +
      ∑ a, combination (G.publicBlocks y z a) (G.C.mulVec (v a))) = G.family.test y z t v := by
  rw [evaluate_M1]
  have hfirst := funext (G.first_eq y z)
  have hpub : (fun a g => evaluate (G.frame y z) (G.publicBlocks y z a g)) =
      fun a g => Matrix.of (G.measuredHessian (y,companionRead G.raw z) a g) := by
    funext a g
    exact pull_hessian _ _ _ _ _ _
  rw [hfirst,hpub]
  rfl

variable {H₀ M : Type*} [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H₀ M] [T2Space M] [IsManifold I ∞ M]

/-- A common conull choice excludes every long-support null of the
actual funded layout, uniformly in both nuisance vectors. The detector
code vectors assigned to the names have yet to be chosen. -/
theorem ae_funded_table_exclusion (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ i)) (c : M)
    (hfoot : MapsTo G.foot G.host (extChartAt I c).target) (hn : 0 < n)
    (hdim : Module.finrank ℝ Y + f + 2*m < (n+1).choose 2) :
    ∀ᵐ u ∂(volume : Measure (Fin p → ℝ)), ∀ y ∈ G.host, ∀ t : Fin (f+1) → ℝ,
      3*n < unrelatedCount G.U (fun i => G.D y i*t i) → ∀ v : Fin 2 → Fin m → ℝ,
      let z := markedAffineAtlasJets A coords f₀ c G.foot (u,y)
      evaluate (G.frame y z) (combination (fun i => Funded.covectorSquare (G.rowFirst i)) (fun i => G.D y i*t i) +
        ∑ a, combination (G.publicBlocks y z a) (G.C.mulVec (v a))) ≠ 0 := by
  filter_upwards [G.family.ae_no_large_material_null A coords f₀ hf c hfoot hn hdim] with u hu
  intro y hy t ht v z
  rw [G.test_eq]
  exact hu y hy t ht v

/-- After this raw election, the detector can vary freely. The sparse plane
and detector inputs have precisely their original meanings, while the
large-support M1 exclusion has already been established on the same table. -/
theorem ae_full_rank_after_detection (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ i)) (c : M)
    (hfoot : MapsTo G.foot G.host (extChartAt I c).target) (hn : 0 < n)
    (hdim : Module.finrank ℝ Y + f + 2*m < (n+1).choose 2) (hC : CodeHasDistance G.C) :
    ∀ᵐ u ∂(volume : Measure (Fin p → ℝ)), ∀ y ∈ G.host, ∀ (a : ℕ) (R : Matrix (Fin a) (Fin n) ℝ)
      (receiver : Fin (f+1) → Fin 2) (amp : Fin (f+1) → ℝ) (V : Fin (f+1) → Fin m → ℝ) (δ : ℝ),
      let z := markedAffineAtlasJets A coords f₀ c G.foot (u,y)
      let P := G.frame y z
      let B := fun i => Funded.covectorSquare (G.rowFirst i)
      let H := G.publicBlocks y z
      δ ≠ 0 → (∀ a, ¬ G.enabled a → ∀ i, receiver i = a → amp i = 0) →
      DetectsRelations (actualRows P B) receiver (G.D y) amp V →
      FixedPlaneRankExclusion n (R*P) B (twoTypeBlocks H) G.U →
      Function.Injective (combinationLinearMap (coordinateMasterRows P B receiver (G.D y) amp δ G.C V H)) := by
  filter_upwards [G.ae_funded_table_exclusion A coords f₀ hf c hfoot hn hdim] with u hu
  intro y hy a R receiver amp V δ z P B H hδ hoff hdetect hsmall
  let θ := G.angle₁ (y,companionRead G.raw z)
  let φ := G.angle₂ (y,companionRead G.raw z)
  apply MasterGroup.actual_table_independent G.layout G.enabled (oldFirst G.old) (fallbackFirst G.fallback)
    G.name receiver (G.D y) amp δ hδ G.C V θ φ P hC hdetect hoff
  apply tableFormal_rank_of_M1_tests G.layout G.enabled (oldFirst G.old) (fallbackFirst G.fallback)
    G.name receiver (G.D y) amp δ G.C V θ φ P R G.U hsmall
  exact hu y hy

end Inputs

end FundedMaterial

end CriticalEmbedding.Incidence.LargeSupport
