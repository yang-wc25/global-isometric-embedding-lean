import CriticalEmbedding.Coefficients.NativeOriginalOpenedReserve

/-!
# Ordinary spectrum windows before material specialization

The two physical read tables, their axial coordinates and their common
opening reserve are proved for arbitrary finite linear spaces. The
material spectrum specializes these statements at its original mark.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter
open scoped Classical ContDiff BigOperators Topology

namespace OrdinarySpectrumWindow

section OpeningTables

open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise

variable {I K A Y : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem table_basis (B : I → A →L[ℝ] Y →L[ℝ] ℝ)
    (r : Fin 2 → A) (l : K → Y) (ν : Fin 2) (M : Matrix I K ℝ)
    (entries : ∀ i k,B i (r ν) (l k)=M i k) :
    openingReadTable B r l (Pi.single ν 1)=M := by
  let w : Fin 2 → Matrix I K ℝ := fun j => Matrix.of (fun i k => B i (r j) (l k))
  have hw : openingReadTable B r l (Pi.single ν 1) = w ν := by
    change (Pi.basisFun ℝ (Fin 2)).constr ℝ w (Pi.single ν 1) = w ν
    simpa only [Pi.basisFun_apply] using (Pi.basisFun ℝ (Fin 2)).constr_basis ℝ w ν
  exact hw.trans (Matrix.ext entries)

theorem table_eq (B : I → A →L[ℝ] Y →L[ℝ] ℝ)
    (r : Fin 2 → A) (l : K → Y) (M : Fin 2 → Matrix I K ℝ)
    (entries : ∀ ν i k,B i (r ν) (l k)=M ν i k) :
    openingReadTable B r l=(Pi.basisFun ℝ (Fin 2)).constr ℝ M := by
  let w : Fin 2 → Matrix I K ℝ := fun j => Matrix.of (fun i k => B i (r j) (l k))
  have eq : w=M := funext fun ν => Matrix.ext (entries ν)
  exact congrArg (fun u : Fin 2 → Matrix I K ℝ => (Pi.basisFun ℝ (Fin 2)).constr ℝ u) eq

theorem reserve_of_opened_frames
    (X : I → A →L[ℝ] Y →L[ℝ] ℝ) (F : I → A →L[ℝ] A →L[ℝ] Y →L[ℝ] ℝ)
    (u : ℝ×ℝ → A) (r : ℝ×ℝ → Fin 2 → A) (l : ℝ×ℝ → Fin 2 → Y)
    (u₀ : A) (r₀ : Fin 2 → A) (v : K → Y) (a c₀ c₁ : K → ℝ)
    (ind : LinearIndependent ℝ ![a,c₀])
    (atCenter : ∀ t,u (0,t)=u₀ ∧ r (0,t)=r₀ ∧
      l (0,t)=![∑ i,a i • v i,∑ i,(c₀+t • c₁) i • v i])
    (smooth : ∀ᶠ y in 𝓝 ((0,0):ℝ×ℝ),ContDiffAt ℝ ∞ u y ∧
      (∀ i,ContDiffAt ℝ ∞ (fun z => r z i) y) ∧ ∀ i,ContDiffAt ℝ ∞ (fun z => l z i) y)
    (b : Fin 2 → Fin 2 → ℝ)
    (certificate :
      let P₀ := openingReadTable X r₀ v
      let V₀ := openingReadTable (fun i => F i u₀) r₀ v
      let U := columnsOfRealImag (P₀ (b 0)) (P₀ (b 1))
      let W := columnsOfRealImag (V₀ (b 0)) (V₀ (b 1))
      0<physicalRealForm U W a a ∧ 0<physicalRealForm U W c₀ c₀ ∧ physicalRealForm U W a c₀=0 ∧
      ∀ t : ℝ,physicalCompatibilityRealForm U W a (c₀+t • c₁)=0 ∧
        physicalCompatibilityImagForm U W a (c₀+t • c₁)=0 ∧ physicalImagForm U W a (c₀+t • c₁)=t)
    {frames : ℝ×ℝ → Prop} (hf : ∀ᶠ y in 𝓝 ((0,0):ℝ×ℝ),frames y) :
    ∃ radius gain : ℝ,0<radius ∧ 0<gain ∧
      (∀ t : ℝ,|t|≤radius → ∀ z : Fin 2 → ℝ,‖z‖=1 → gain≤‖∑ i,z i • ![a,c₀+t • c₁] i‖) ∧
      (∀ y∈Metric.ball ((0,0):ℝ×ℝ) radius,frames y) ∧
      ∀ good : ℝ×ℝ → Prop,(∀ᶠ y in 𝓝 ((0,0):ℝ×ℝ),y.1≠0 → good y) → ∀ α : ℝ,0<α →
        OriginalOpeningReserve (fun y => openingReadTable X (r y) (l y))
          (fun y => openingReadTable (fun i => F i (u y)) (r y) (l y)) b good (min α radius) := by
  obtain ⟨pSmooth,vSmooth,matched⟩ := opening_gaussian_germs X F u r l u₀ r₀ v a c₀ c₁ atCenter smooth b
  obtain ⟨ρ,gain,pr,pg,low⟩ := crossing_coefficient_gain a c₀ c₁ ind
  have hframes : {y | frames y} ∈ 𝓝 ((0,0):ℝ×ℝ) := hf
  obtain ⟨δ,hδ,ball⟩ := Metric.mem_nhds_iff.mp hframes
  have pos : 0<min ρ δ := lt_min pr hδ
  refine ⟨min ρ δ,gain,pos,pg,fun t ht => low t (ht.trans (min_le_left _ _)),
    fun _ hy => ball (Metric.ball_subset_ball (min_le_right _ _) hy),?_⟩
  intro good hg α hα
  let P₀ := openingReadTable X r₀ v
  let V₀ := openingReadTable (fun i => F i u₀) r₀ v
  exact buy_original_opening_reserve (fun y => openingReadTable X (r y) (l y))
    (fun y => openingReadTable (fun i => F i (u y)) (r y) (l y)) b
    (columnsOfRealImag (P₀ (b 0)) (P₀ (b 1))) (columnsOfRealImag (V₀ (b 0)) (V₀ (b 1)))
    a c₀ c₁ (min α (min ρ δ)) (lt_min hα pos) good hg certificate pSmooth vSmooth (.of_forall matched)

end OpeningTables

/- A single reference family determines both central rows for every
time. Injectivity recovers their Riesz coordinates from the physical
readings. Expansion in the elected basis then gives the actual sums. -/
theorem axis_coordinates {J V Y H : Type*} [Fintype J]
    [AddCommMonoid V] [Module ℝ V] [AddCommMonoid Y] [Module ℝ Y]
    (S : Submodule ℝ V) (base : Module.Basis J ℝ S)
    (vec : J → V) (same : ∀ i, (base i : V) = vec i)
    (R : V ≃ₗ[ℝ] Y) (read : V → H) (inj : Injective read)
    (l : ℝ×ℝ → Fin 2 → Y) (a c₀ c₁ : J → ℝ)
    (axis : ∀ t : ℝ, (fun i => read (R.symm (l (0,t) i))) =
      ![read (base.equivFun.symm a).val, read (base.equivFun.symm (c₀+t • c₁)).val]) :
    ∀ t : ℝ, l (0,t) = ![∑ i,a i • R (vec i), ∑ i,(c₀+t • c₁) i • R (vec i)] := by
  have weights (z : J → ℝ) : R (base.equivFun.symm z).val = ∑ i,z i • R (vec i) := by
    rw [Module.Basis.equivFun_symm_apply]
    simp only [Submodule.coe_sum,Submodule.coe_smul,map_sum,map_smul,same]
  have recover (y : Y) (z : J → ℝ)
      (h : read (R.symm y) = read (base.equivFun.symm z).val) : y = ∑ i,z i • R (vec i) :=
    (R.apply_symm_apply y).symm.trans ((congrArg R (inj h)).trans (weights z))
  intro t
  funext i
  fin_cases i
  · exact recover _ a (congrFun (axis t) 0)
  · exact recover _ (c₀+t • c₁) (congrFun (axis t) 1)

theorem injective_of_two_independent_images
    {X Y : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (T : X →ₗ[ℝ] Y) (x : Fin 2 → X)
    (dim : finrank ℝ X=2) (ind : LinearIndependent ℝ (fun i => T (x i))) :
    Injective T := by
  classical
  let y : Fin 2 → LinearMap.range T := fun i => ⟨T (x i),x i,rfl⟩
  have yi : LinearIndependent ℝ y := LinearIndependent.of_comp (LinearMap.range T).subtype ind
  have bound : 2 ≤ finrank ℝ (LinearMap.range T) := by simpa using yi.fintype_card_le_finrank
  have total := T.finrank_range_add_finrank_ker
  have zero : finrank ℝ (LinearMap.ker T)=0 := by omega
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp zero)

end OrdinarySpectrumWindow

/-- Keep the original interval and every spectral and divisor receipt
while applying a condition proved on its ambient ball. -/
theorem OriginalOpeningReserve.map_in_ball {«ι» : Type*} [Fintype «ι»] [DecidableEq «ι»]
    {P V : (ℝ×ℝ) → (Fin 2 → ℝ) →ₗ[ℝ] Matrix «ι» (Fin 2) ℝ} {b : Fin 2 → Fin 2 → ℝ}
    {g h : ℝ×ℝ → Prop} {δ : ℝ} (bought : OriginalOpeningReserve P V b g δ)
    (keep : ∀ y∈Metric.ball ((0,0):ℝ×ℝ) δ,g y → h y) : OriginalOpeningReserve P V b h δ := by
  obtain ⟨p,L,t,R,slope,gap,c,cap,price,d,root,H,hp,pb,hL,Lt,tR,Rb,ps,pg,pc,cc,pprice,
    lo,hi,hit,irr,unique,inverse,«on»,tail⟩ := bought
  refine ⟨p,L,t,R,slope,gap,c,cap,price,d,root,H,hp,pb,hL,Lt,tR,Rb,ps,pg,pc,cc,pprice,
    lo,hi,hit,irr,unique,inverse,?_,tail⟩
  intro s hs
  have small : (p,s)∈Metric.ball ((0,0):ℝ×ℝ) δ := by
    have hpos : 0<s := hL.trans_le hs.1
    simpa [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,abs_of_pos hp,abs_of_pos hpos] using
      max_lt pb (hs.2.trans_lt Rb)
  exact ⟨keep _ small («on» s hs).1,(«on» s hs).2⟩

#print axioms OrdinarySpectrumWindow.table_basis
#print axioms OrdinarySpectrumWindow.table_eq
#print axioms OrdinarySpectrumWindow.reserve_of_opened_frames
#print axioms OrdinarySpectrumWindow.axis_coordinates
#print axioms OrdinarySpectrumWindow.injective_of_two_independent_images
#print axioms OriginalOpeningReserve.map_in_ball

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
