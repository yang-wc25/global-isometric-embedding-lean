import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly

/-! The signed row in a full receiver can be read in any chart
containing its physical mask. No extension of the phase identity
beyond the overlap and no inverse for the row are needed. -/

noncomputable section
open Set Function Metric Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence.RegisteredGridSpectrum
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false

local notation "Letter" => (ℕ ⊕ ℕ)

private theorem receiver_average (p u v : ℂ) (t : ℝ) :
    (p*((t:ℂ)*(u+v)/2)).re = (t*(p*u).re+t*(p*v).re)/2 := by
  have split : p*((t:ℂ)*(u+v)/2) = ((t/2:ℝ):ℂ)*(p*u+p*v) := by push_cast; ring
  rw [split]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,zero_mul,sub_zero]
  ring

variable {idx M Cut S : Type*} {n : ℕ} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M] [CompactSpace M]
  [Fintype Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (site : MixedPhysicalSite Letter idx n M) (phase : Letter → M → ℝ) (wave : Letter → ℝ)
  {U V Z : MixedPhysicalWeight Letter n M} {i : Fin 3}
  (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)

/-- The owner may depend on the selected slot. Only containment of
the grid mask is used, including for distinct letters on one ray.
Both signs use the same chosen local representative. -/
theorem signed_receiver_principal (a : Fin G.count) (owner : idx)
    (row : Letter →₀ ℤ)
    (orient : mixedGridLabel G.labels a = row ∨ mixedGridLabel G.labels a = -row)
    (room : Set M) :
    let L := site.withMaterialPhases phase wave
    let c := mixedGridCell G.labels a
    let e := L.chart owner
    let k := fun (w : MixedPhysicalWeight Letter n M) ↦ w.carriers (L.phase owner) (L.wavelength owner)
    let source := fun y ↦ G.partition c (e.symm y)
    let rows := quarticFoldedSourceRows j (k U) (k V) (k Z) e e row i source
    let carrier := materialIntegerPhase row (L.phase owner) (L.wavelength owner)
    let principal := integerReturnPrincipal j rows
    tsupport (G.partition c) ⊆ room → room ⊆ e.source →
    (∀ y ∈ e.target, e.symm y ∉ room → ∀ u v, principal u v y = 0) ∧
    ∀ b z, z ∈ (L.chart b).target → ∀ u v,
      (observedIntegerCarrier e (L.chart b) e.target carrier z *
        observedIntegerPrincipal e (L.chart b) e.target principal u v z).re =
      (G.entry a b z u v + G.entry a b z v u)/2 := by
  classical
  intro L c e k source rows carrier principal caught inside
  constructor
  · intro y _ off u v
    have zero : source y = 0 := by
      by_contra nz
      exact off (caught (subset_tsupport (G.partition c : M → ℝ) nz))
    have killed : rows.1 y = 0 ∧ rows.2 y = 0 := by
      simp [rows,quarticFoldedSourceRows,zero]
    simp [principal,integerReturnPrincipal,killed.1,killed.2]
  intro b z hz u v
  let ob := L.chart b
  let x := ob.symm z
  let y := e x
  let J := fderiv ℝ ((e : M → CriticalEmbedding.E n) ∘ (ob.symm : CriticalEmbedding.E n → M)) z
  let p := materialIntegerPhase row (L.phase b) (L.wavelength b) z
  let f := fun u v ↦ foldedIntegerSource (L.forcing U V Z i b u v z) row
  have entry (u v : CriticalEmbedding.E n) :
      G.entry a b z u v = G.partition c x * (p * f u v).re :=
    oriented_entry site phase wave G a row orient b z u v hz
  rw [entry u v,entry v u]
  by_cases overlap : z ∈ integerModeSolveOverlap e (L.chart b) e.target
  · have hit : x ∈ e.source := overlap.1.2
    have target : y ∈ e.target := e.map_source hit
    have identity : ((e : M → CriticalEmbedding.E n) ∘ (e.symm : CriticalEmbedding.E n → M)) =ᶠ[𝓝 y] id :=
      (show EqOn ((e : M → CriticalEmbedding.E n) ∘ (e.symm : CriticalEmbedding.E n → M)) id
        e.target from fun t ht ↦ e.right_inv ht).eventuallyEq_of_mem (e.open_target.mem_nhds target)
    have jac (t : CriticalEmbedding.E n) :
        fderiv ℝ ((e : M → CriticalEmbedding.E n) ∘ (e.symm : CriticalEmbedding.E n → M)) y t = t := by
      rw [identity.fderiv_eq,fderiv_id] <;> rfl
    have compare (u v : CriticalEmbedding.E n) : L.forcing U V Z i b u v z =
        L.forcing U V Z i owner (J u) (J v) y :=
      L.forcing_chart_transition U V Z i b owner z u v hz hit
        (U.materialAgreement_of_pullback site phase wave hz hit)
        (fun _ ↦ V.materialAgreement_of_pullback site phase wave hz hit)
        (fun _ ↦ Z.materialAgreement_of_pullback site phase wave hz hit)
    have folded : principal (J u) (J v) y = (source y:ℂ) * (f u v+f v u)/2 := by
      dsimp only [f]
      rw [compare u v,compare v u]
      have read := quarticFoldedSourceRows_principal j (k U) (k V) (k Z) e e row i source y (J u) (J v)
      change principal (J u) (J v) y = _ at read
      simp only [Function.comp_apply,e.right_inv target,jac] at read
      exact read
    have back : e.symm y = x := e.left_inv hit
    have mask : source y = G.partition c x := congrArg (G.partition c : M → ℝ) back
    have phaseEq : carrier y = p := by
      change (∏ l ∈ row.support, Complex.exp (Complex.I*
        ((phase l (e.symm y)/wave l : ℝ):ℂ))^(row l)) =
        ∏ l ∈ row.support, Complex.exp (Complex.I*((phase l x/wave l : ℝ):ℂ))^(row l)
      rw [back]
    simp only [observedIntegerCarrier,observedIntegerPrincipal,if_pos overlap]
    change (carrier y * principal (J u) (J v) y).re = _
    rw [phaseEq,folded,mask]
    exact receiver_average p (f u v) (f v u) (G.partition c x)
  · have gone : G.partition c x = 0 := by
      by_contra nz
      have ok : x ∈ e.source := inside (caught (subset_tsupport (G.partition c : M → ℝ) nz))
      exact overlap ⟨⟨hz,ok⟩,e.map_source ok⟩
    simp [observedIntegerCarrier,observedIntegerPrincipal,overlap,gone]

#print axioms signed_receiver_principal

end CriticalEmbedding.Convergence.RegisteredGridSpectrum
end
