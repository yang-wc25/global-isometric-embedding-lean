import CriticalEmbedding.Installation.TerminalSignedTemplates

/-!
# A uniform sign margin on the physical kernel

The menu and the linear lower bound for each active site are selected
before the updated row. On its actual kernel, one tag controls both
signs at every allowed scale on the full corresponding Haar body.
-/

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency true

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter MeasureTheory Measure Module Manifold
open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Endpoint
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.Phase1
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.Coefficients.Continuation
open scoped Classical BigOperators ContDiff Topology Matrix.Norms.Elementwise InnerProductSpace

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
local notation "Model" => CriticalEmbedding.E n

private theorem rescale_signed_read {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (row : StrongDual ℝ S) (v : S) (m sg : ℝ) :
    sg*row (m • v) = m*(sg*row v) := by
  rw [map_smul,smul_eq_mul,mul_left_comm]

/-- Specialize one active tag without changing its law or section. -/
abbrev native_active_template_physical_family
    {Idx X S : Type*} {k : ℕ} (Tile : Idx→Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (jg : S≃ₗ[ℝ]SymmetricSquare Model) (gm : S≃L[ℝ]StrongDual ℝ S) (gmPos : ∀ v:S,v≠0→0<gm v v)
    (coords : Module.Basis (Fin n) ℝ Model)
    (K : ∀ i,Tile i→Set X) (C : Idx→X→S→L[ℝ]CriticalEmbedding.E k)
    (D₁ : Idx→X→Model→L[ℝ]S→L[ℝ]CriticalEmbedding.E k) (E₀ : ∀ i l,(↥(K i l))×S→ℝ)
    (μ : Idx→ℝ→X×S→∀ d,Measure (NativeMarkSource 96 d))
    (L : Idx→ℝ→X×S→∀ d,Set (NativeMarkSource 96 d))
    (i₀:Idx) (l₀:Tile i₀) (compact:IsCompact (K i₀ l₀))
    (cn:ContinuousOn (C i₀) (K i₀ l₀)) (cd:ContinuousOn (D₁ i₀) (K i₀ l₀))
    (ce:Continuous (E₀ i₀ l₀)) (epos:∀ key v,v≠0 → 0<E₀ i₀ l₀ (key,v))
    (resc:∀ key v (r:ℝ),E₀ i₀ l₀ (key,r•v)=r*r*E₀ i₀ l₀ (key,v))
    (bought : NativeSignedUnitCellBook jg gm coords
      (fun p:(Σ i:Idx,Tile i×Bool) =>K p.1 p.2.1) (fun p=>C p.1) (fun p=>D₁ p.1) (fun p=>E₀ p.1 p.2.1)
      (fun p=>if p.2.2 then (-1:ℝ) else 1)
      (fun p=>μ p.1 (if p.2.2 then (-1:ℝ) else 1)) (fun p=>L p.1 (if p.2.2 then (-1:ℝ) else 1)))
    {ep : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {F₀:M→CriticalEmbedding.E (criticalDim n)}
    {amp:ℝ} (upd : NormalMeanChart (n:=n) S k F₀ ep amp) (V:Set Model) (openV:IsOpen V) (onD:V⊆upd.domain)
    (liftY:Model→X) (test:Model→S→L[ℝ]CriticalEmbedding.E k)
    (rawOn:ContDiffOn ℝ ∞ (fun y:Model=>(liftY y,(test y,fderiv ℝ test y))) V)
    (onto:∀ y∈V,Surjective (test y))
    (undo:∀ y∈V,∃ u:CriticalEmbedding.E k≃L[ℝ]CriticalEmbedding.E k,
      (∀ v,upd.row y v=u (test y v)) ∧
      ∀ h v,v∈(test y).ker → fderiv ℝ upd.row y h v=u (fderiv ℝ test y h v)) :=
  let templates := nativePairedMenu Tile jg gm coords K C D₁ E₀ μ L i₀ l₀
    compact cn cd ce epos resc bought
  let z := templates.anchor
  let labelAt := templates.labelAt
  let sites := templates.sites
  let tags := templates.tags
  let region := templates.region
  let part := templates.part
  let info := templates.info
  let centers := (Classical.choice bought).centers
  let cells := (Classical.choice bought).cell
  let purchase := Classical.choice bought
  let addr := fun b:Bool=>(⟨i₀,l₀,b⟩:Σ i:Idx,Tile i×Bool)
  fun (site:↥sites) (t:↥(tags site)) (bit:Bool) (x:Model) (hx:x∈V)
      (inSupport:(liftY x,(test x,fderiv ℝ test x))∈tsupport (part site)) =>
    let key := z t.val.val bit
    let lab := labelAt t.val.val bit
    let c := cells (addr bit) lab
    let center := centers (addr bit) lab.val
    let sign : ℝ := if bit then -1 else 1
    let radius := purchase.r (addr bit)
    let tests := Metric.ball key.val.2 radius
    let room := info.2.2 site
    native_original_physical_window_on_template (n:=n) upd jg gm gmPos coords center c
      (purchase.guards (addr bit) lab).1 (μ i₀ sign lab.val.val c.d) (L i₀ sign lab.val.val c.d)
      key.val.2 sign radius (purchase.windows (addr bit) lab).2.2.1 tests
      (region site) room.1 (room.2.2.2.2 t bit)
      V openV onD liftY test rawOn onto undo x hx (info.1 site inSupport)

#print axioms native_active_template_physical_family

/-- The strictly positive coefficient is fixed for each site before
the updated chart is supplied. -/
abbrev native_prepaid_physical_signed_parameter_window
    {Idx X S : Type*} {k : ℕ} (Tile : Idx→Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (jg : S≃ₗ[ℝ]SymmetricSquare Model) (gm : S≃L[ℝ]StrongDual ℝ S) (gmPos : ∀ v:S,v≠0→0<gm v v)
    (coords : Module.Basis (Fin n) ℝ Model)
    (K : ∀ i,Tile i→Set X) (C : Idx→X→S→L[ℝ]CriticalEmbedding.E k)
    (D₁ : Idx→X→Model→L[ℝ]S→L[ℝ]CriticalEmbedding.E k) (E₀ : ∀ i l,(↥(K i l))×S→ℝ)
    (μ : Idx→ℝ→X×S→∀ d,Measure (NativeMarkSource 96 d))
    (L : Idx→ℝ→X×S→∀ d,Set (NativeMarkSource 96 d))
    (i₀:Idx) (l₀:Tile i₀) (compact:IsCompact (K i₀ l₀))
    (cn:ContinuousOn (C i₀) (K i₀ l₀)) (cd:ContinuousOn (D₁ i₀) (K i₀ l₀))
    (ce:Continuous (E₀ i₀ l₀)) (epos:∀ key v,v≠0 → 0<E₀ i₀ l₀ (key,v))
    (resc:∀ key v (r:ℝ),E₀ i₀ l₀ (key,r•v)=r*r*E₀ i₀ l₀ (key,v))
    (bought : NativeSignedUnitCellBook jg gm coords
      (fun p:(Σ i:Idx,Tile i×Bool) =>K p.1 p.2.1) (fun p=>C p.1) (fun p=>D₁ p.1) (fun p=>E₀ p.1 p.2.1)
      (fun p=>if p.2.2 then (-1:ℝ) else 1)
      (fun p=>μ p.1 (if p.2.2 then (-1:ℝ) else 1)) (fun p=>L p.1 (if p.2.2 then (-1:ℝ) else 1))) :=
  let templates := nativePairedMenu Tile jg gm coords K C D₁ E₀ μ L i₀ l₀
    compact cn cd ce epos resc bought
  let z := templates.anchor
  let labelAt := templates.labelAt
  let sites := templates.sites
  let tags := templates.tags
  let region := templates.region
  let part := templates.part
  let info := templates.info
  let centers := (Classical.choice bought).centers
  let cells := (Classical.choice bought).cell
  let purchase := Classical.choice bought
  let addr := fun b:Bool=>(⟨i₀,l₀,b⟩:Σ i:Idx,Tile i×Bool)
  let ray := native_prepaid_signed_ray_collar Tile jg gm coords K C D₁ E₀ μ L
    i₀ l₀ compact cn cd ce epos resc bought
  let pad := ray.choose
  let keep := ray.choose_spec.2.2
  let paid := fun site:↥sites => native_paired_owner_stress_floor
    (fun (t:↥(tags site)) (bit:Bool)=>(z t.val.val bit).val.2)
    (fun bit:Bool=>purchase.r (addr bit))
    (fun bit=>(purchase.radii (addr bit)).1)
  And.intro (fun site:↥sites=>(paid site).choose_spec.1)
  (fun {ep : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {F₀:M→CriticalEmbedding.E (criticalDim n)}
    {amp:ℝ} (upd : NormalMeanChart (n:=n) S k F₀ ep amp) (V:Set Model) (openV:IsOpen V) (onD:V⊆upd.domain)
    (liftY:Model→X) (test:Model→S→L[ℝ]CriticalEmbedding.E k)
    (rawOn:ContDiffOn ℝ ∞ (fun y:Model=>(liftY y,(test y,fderiv ℝ test y))) V)
    (onto:∀ y∈V,Surjective (test y))
    (undo:∀ y∈V,∃ u:CriticalEmbedding.E k≃L[ℝ]CriticalEmbedding.E k,
      (∀ v,upd.row y v=u (test y v)) ∧
      ∀ h v,v∈(test y).ker → fderiv ℝ upd.row y h v=u (fderiv ℝ test y h v)) =>
    let par := fun y:Model=>(liftY y,(test y,fderiv ℝ test y))
    let physical := native_active_template_physical_family Tile jg gm gmPos coords K C D₁ E₀ μ L
      i₀ l₀ compact cn cd ce epos resc bought upd V openV onD liftY test rawOn onto undo
    fun (obs:Set Model) (sub:obs⊆V) (scan:MapsTo par obs pad) (y:Model) (hy:y∈obs)
        (site:↥sites) (hs:par y∈tsupport (part site)) =>
    let hyV := sub hy
    let base := par y
    let sight := fun (t:↥(tags site)) (bit:Bool) =>
      let lab := labelAt t.val.val bit
      let c := cells (addr bit) lab
      let center := centers (addr bit) lab.val
      let proto := (z t.val.val bit).val.2
      c.sampledStress jg center.chart ((base.1,proto),base.2)
    let bodyAt := fun (t:↥(tags site)) (bit:Bool) =>
      let lab := labelAt t.val.val bit
      let c := cells (addr bit) lab
      L i₀ (if bit then (-1:ℝ) else 1) lab.val.val c.d
    let signedAt := fun (v:S) (nv:v≠0) (kv:v∈(upd.row y).ker) =>
      show ∃ t:↥(tags site),∀ bit:Bool,∀ a:ℝ,0≤a → a≤purchase.r (addr bit) →
          ∀ η∈bodyAt t bit,(paid site).choose*‖v‖<sight t bit v (if bit then -1 else 1) a η from by
        have kt : test y v=0 := by
          obtain ⟨U₀,read,_⟩ := undo y hyV
          apply U₀.injective
          rw [←read v,map_zero]
          exact kv
        obtain ⟨t,m,hm,marks⟩ := keep base (scan hy) site hs v nv kt
        refine ⟨t,?_⟩
        intro bit a ha hrad η hη
        let room := info.2.2 site
        have receiptAt := (room.2.2.2.2 t bit base (info.1 site hs)).2 (m • v) (marks bit) a ha hrad η hη
        have read : sight t bit (m • v) (if bit then -1 else 1) a η =
            m*sight t bit v (if bit then -1 else 1) a η := by
          dsimp only [sight,CriticalEmbedding.SignedPencils.P04.NativeMarkedCell.sampledStress]
          exact rescale_signed_read _ _ _ _
        change purchase.r (addr bit)<sight t bit (m • v) (if bit then -1 else 1) a η at receiptAt
        rw [read] at receiptAt
        exact (paid site).choose_spec.2 t v nv m hm
          (fun b => by
            have hb := Metric.mem_ball.mp (marks b)
            rw [dist_eq_norm] at hb
            exact hb) bit _ receiptAt
    And.intro (fun (t:↥(tags site)) (bit:Bool) => physical site t bit y hyV hs) signedAt
  )

#print axioms native_prepaid_physical_signed_parameter_window

/-- Forget the quantitative coefficient while keeping the same
site, parameter set, and simultaneous sign pair. -/
abbrev native_physical_signed_parameter_window
    {Idx X S : Type*} {k : ℕ} (Tile : Idx→Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (jg : S≃ₗ[ℝ]SymmetricSquare Model) (gm : S≃L[ℝ]StrongDual ℝ S) (gmPos : ∀ v:S,v≠0→0<gm v v)
    (coords : Module.Basis (Fin n) ℝ Model)
    (K : ∀ i,Tile i→Set X) (C : Idx→X→S→L[ℝ]CriticalEmbedding.E k)
    (D₁ : Idx→X→Model→L[ℝ]S→L[ℝ]CriticalEmbedding.E k) (E₀ : ∀ i l,(↥(K i l))×S→ℝ)
    (μ : Idx→ℝ→X×S→∀ d,Measure (NativeMarkSource 96 d))
    (L : Idx→ℝ→X×S→∀ d,Set (NativeMarkSource 96 d))
    (i₀:Idx) (l₀:Tile i₀) (compact:IsCompact (K i₀ l₀))
    (cn:ContinuousOn (C i₀) (K i₀ l₀)) (cd:ContinuousOn (D₁ i₀) (K i₀ l₀))
    (ce:Continuous (E₀ i₀ l₀)) (epos:∀ key v,v≠0 → 0<E₀ i₀ l₀ (key,v))
    (resc:∀ key v (r:ℝ),E₀ i₀ l₀ (key,r•v)=r*r*E₀ i₀ l₀ (key,v))
    (bought : NativeSignedUnitCellBook jg gm coords
      (fun p:(Σ i:Idx,Tile i×Bool) =>K p.1 p.2.1) (fun p=>C p.1) (fun p=>D₁ p.1) (fun p=>E₀ p.1 p.2.1)
      (fun p=>if p.2.2 then (-1:ℝ) else 1)
      (fun p=>μ p.1 (if p.2.2 then (-1:ℝ) else 1)) (fun p=>L p.1 (if p.2.2 then (-1:ℝ) else 1)))
    {ep : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {F₀:M→CriticalEmbedding.E (criticalDim n)}
    {amp:ℝ} (upd : NormalMeanChart (n:=n) S k F₀ ep amp) (V:Set Model) (openV:IsOpen V) (onD:V⊆upd.domain)
    (liftY:Model→X) (test:Model→S→L[ℝ]CriticalEmbedding.E k)
    (rawOn:ContDiffOn ℝ ∞ (fun y:Model=>(liftY y,(test y,fderiv ℝ test y))) V)
    (onto:∀ y∈V,Surjective (test y))
    (undo:∀ y∈V,∃ u:CriticalEmbedding.E k≃L[ℝ]CriticalEmbedding.E k,
      (∀ v,upd.row y v=u (test y v)) ∧
      ∀ h v,v∈(test y).ker → fderiv ℝ upd.row y h v=u (fderiv ℝ test y h v)) :=
  let paid := native_prepaid_physical_signed_parameter_window (M:=M) Tile jg gm gmPos coords K C D₁ E₀ μ L
    i₀ l₀ compact cn cd ce epos resc bought
  let useAt := paid.2 upd V openV onD liftY test rawOn onto undo
  fun obs sub scan y hy site hs =>
    let receipt := useAt obs sub scan y hy site hs
    And.intro receipt.1 (fun v nv kv =>
      (receipt.2 v nv kv).imp (fun t ht bit a ha hrad η hη =>
        (mul_nonneg (paid.1 site).le (norm_nonneg v)).trans_lt (ht bit a ha hrad η hη)))

#print axioms native_physical_signed_parameter_window

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
