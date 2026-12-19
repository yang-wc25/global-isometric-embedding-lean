import CriticalEmbedding.Installation.TerminalSignedTemplates

/-!
# A uniform sign margin on the physical kernel

The menu and the linear lower bound for each active site are selected
before the updated row. On its actual kernel, one tag controls both
signs at every allowed scale on the full corresponding Haar body.
-/

noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter MeasureTheory Measure Module Manifold
open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Endpoint
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.Phase1
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.Coefficients.Continuation
open scoped Classical BigOperators ContDiff Topology Matrix.Norms.Elementwise InnerProductSpace

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ}
local notation "Model" => CriticalEmbedding.E n

private theorem rescale_signed_read {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (row : StrongDual ℝ S) (v : S) (m sg : ℝ) :
    sg*row (m • v) = m*(sg*row v) := by
  rw [map_smul,smul_eq_mul,mul_left_comm]

private theorem sampledStress_smul
    {A P S : Type*} {k : ℕ}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (c : NativeMarkedCell 96 A P Model S (CriticalEmbedding.E k) (Fin n))
    (j : S ≃ₗ[ℝ] SymmetricSquare Model) (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ Model)
    (v : A × ((S →L[ℝ] CriticalEmbedding.E k) × (Model →L[ℝ] S →L[ℝ] CriticalEmbedding.E k)))
    (σ : S) (m sg a : ℝ) (t : NativeMarkSource 96 c.d) :
    c.sampledStress j chart v (m • σ) sg a t = m * c.sampledStress j chart v σ sg a t := by
  dsimp only [NativeMarkedCell.sampledStress]
  exact rescale_signed_read _ _ _ _

private theorem signed_margin_of_collar
    {Tag S : Type*} {k : ℕ} [Fintype Tag]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    (row test : S →L[ℝ] CriticalEmbedding.E k)
    (undo : ∃ u : CriticalEmbedding.E k ≃L[ℝ] CriticalEmbedding.E k, ∀ v, row v = u (test v))
    (proto : Tag → Bool → S) (rad : Bool → ℝ) (hrad : ∀ b, 0 < rad b)
    (Body : Tag → Bool → Type*) (inBody : ∀ t b, Set (Body t b))
    (sight : ∀ t b, S → ℝ → ℝ → Body t b → ℝ)
    (hscale : ∀ t b v m a η,
      sight t b (m • v) (if b then (-1 : ℝ) else 1) a η =
        m * sight t b v (if b then (-1 : ℝ) else 1) a η)
    (hkeep : ∀ v : S, v ≠ 0 → test v = 0 →
      ∃ (t : Tag) (m : ℝ), 0 < m ∧ ∀ b, m • v ∈ Metric.ball (proto t b) (rad b))
    (hreceipt : ∀ t b w, w ∈ Metric.ball (proto t b) (rad b) →
      ∀ a : ℝ, 0 ≤ a → a ≤ rad b → ∀ η ∈ inBody t b,
        rad b < sight t b w (if b then (-1 : ℝ) else 1) a η)
    (v : S) (nv : v ≠ 0) (kv : v ∈ row.ker) :
    ∃ t : Tag, ∀ bit : Bool, ∀ a : ℝ, 0 ≤ a → a ≤ rad bit → ∀ η ∈ inBody t bit,
      (native_paired_owner_stress_floor proto rad hrad).choose * ‖v‖ <
        sight t bit v (if bit then (-1 : ℝ) else 1) a η := by
  have kt : test v = 0 := by
    obtain ⟨U₀, read⟩ := undo
    apply U₀.injective
    rw [← read v, map_zero]
    exact kv
  obtain ⟨t, m, hm, marks⟩ := hkeep v nv kt
  refine ⟨t, ?_⟩
  intro bit a ha ha_le η hη
  have receiptAt := hreceipt t bit (m • v) (marks bit) a ha ha_le η hη
  rw [hscale t bit v m a η] at receiptAt
  exact (native_paired_owner_stress_floor proto rad hrad).choose_spec.2 t v nv m hm
    (fun b => by
      have hb := Metric.mem_ball.mp (marks b)
      rw [dist_eq_norm] at hb
      exact hb) bit _ receiptAt

/-- Specialize one active tag without changing its law or section. -/
theorem native_active_template_physical_family
    {M : Type*} [TopologicalSpace M]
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
      ∀ h v,v∈(test y).ker → fderiv ℝ upd.row y h v=u (fderiv ℝ test y h v)) :
    let templates := nativePairedMenu Tile jg gm coords K C D₁ E₀ μ L i₀ l₀
      compact cn cd ce epos resc bought
    let z := templates.anchor
    let labelAt := templates.labelAt
    let sites := templates.sites
    let tags := templates.tags
    let region := templates.region
    let part := templates.part
    let purchase := Classical.choice bought
    let centers := purchase.centers
    let cells := purchase.cell
    let addr := fun b:Bool=>(⟨i₀,l₀,b⟩:Σ i:Idx,Tile i×Bool)
    ∀ (site:↥sites) (t:↥(tags site)) (bit:Bool) (x:Model) (_hx:x∈V)
        (_inSupport:(liftY x,(test x,fderiv ℝ test x))∈tsupport (part site)),
      let key := z t.val.val bit
      let lab := labelAt t.val.val bit
      let c := cells (addr bit) lab
      let center := centers (addr bit) lab.val
      let sign : ℝ := if bit then -1 else 1
      let radius := purchase.r (addr bit)
      let tests := Metric.ball key.val.2 radius
      let par := fun y:Model=>(liftY y,(test y,fderiv ℝ test y))
      let O := V∩par ⁻¹' region site
      let rawAt := fun y:Model=>((liftY y,key.val.2),(test y,fderiv ℝ test y))
      let inc := fun p:Model×NativeMarkSource 96 c.d=>(rawAt p.1,p.2)
      let guard := (Prod.fst ⁻¹' O)∩(inc ⁻¹' c.guard)
      let ξ := fun p=>center.chart (1,c.angle (inc p))
      let offset := fun y=>c.sectionPoint (rawAt y)
      IsOpen O ∧ x∈O ∧ O⊆V ∧
      IsOpen guard ∧ (x,offset x)∈guard ∧
      (∀ p∈guard,nativePhysicalPair jg (upd.metric p.1) coords (upd.row p.1) (fderiv ℝ upd.row p.1)
          (ξ p) (c.right (inc p)) (c.left (inc p)) =
        nativePhysicalPair jg (upd.metric p.1) coords (test p.1) (fderiv ℝ test p.1)
          (ξ p) (c.right (inc p)) (c.left (inc p)) ∧
        NativePhysicalSampleAt jg (upd.metric p.1) coords (upd.row p.1) (fderiv ℝ upd.row p.1)
          (ξ p) (c.right (inc p)) (c.left (inc p)) (c.hessian (inc p))) ∧
      NativeFiberSampling (μ i₀ sign lab.val.val c.d)
        (fun p=>nativePhysicalRatio jg (upd.metric p.1) coords (upd.row p.1)
          (fderiv ℝ upd.row p.1) (ξ p) (c.right (inc p)) (c.left (inc p)) (c.hessian (inc p)))
        x (offset x) guard (L i₀ sign lab.val.val c.d) c.scale c.constant c.cutoff ∧
        ContDiffOn ℝ ∞ offset O ∧
        (∀ y∈O,∀ a:ℝ,0<a → a≤radius → MapsTo (fun p=>(y,offset y+a • p)) (L i₀ sign lab.val.val c.d) guard) ∧
        ∀ y∈O,∀ v∈tests,∀ a:ℝ,0≤a → a≤radius → ∀ p∈L i₀ sign lab.val.val c.d,
          radius<c.sampledStress jg center.chart (rawAt y) v sign a p :=
  fun site t bit x hx inSupport =>
    let templates := nativePairedMenu Tile jg gm coords K C D₁ E₀ μ L i₀ l₀
      compact cn cd ce epos resc bought
    let z := templates.anchor
    let labelAt := templates.labelAt
    let purchase := Classical.choice bought
    let centers := purchase.centers
    let cells := purchase.cell
    let addr := fun b:Bool=>(⟨i₀,l₀,b⟩:Σ i:Idx,Tile i×Bool)
    let key := z t.val.val bit
    let lab := labelAt t.val.val bit
    let c := cells (addr bit) lab
    let center := centers (addr bit) lab.val
    let sign : ℝ := if bit then -1 else 1
    let radius := purchase.r (addr bit)
    let tests := Metric.ball key.val.2 radius
    let room := templates.info.2.2 site
    native_original_physical_window_on_template (n:=n) upd jg gm gmPos coords center c
      (purchase.guards (addr bit) lab).1 (μ i₀ sign lab.val.val c.d) (L i₀ sign lab.val.val c.d)
      key.val.2 sign radius (purchase.windows (addr bit) lab).2.2.1 tests
      (templates.region site) room.1 (room.2.2.2.2 t bit)
      V openV onD liftY test rawOn onto undo x hx (templates.info.1 site inSupport)

#print axioms native_active_template_physical_family

/-- The strictly positive coefficient is fixed for each site before
the updated chart is supplied. -/
theorem native_prepaid_physical_signed_parameter_window
    {M : Type*} [TopologicalSpace M]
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
      (fun p=>μ p.1 (if p.2.2 then (-1:ℝ) else 1)) (fun p=>L p.1 (if p.2.2 then (-1:ℝ) else 1))) :
    let templates := nativePairedMenu Tile jg gm coords K C D₁ E₀ μ L i₀ l₀
      compact cn cd ce epos resc bought
    let z := templates.anchor
    let labelAt := templates.labelAt
    let sites := templates.sites
    let tags := templates.tags
    let region := templates.region
    let part := templates.part
    let purchase := Classical.choice bought
    let centers := purchase.centers
    let cells := purchase.cell
    let addr := fun b:Bool=>(⟨i₀,l₀,b⟩:Σ i:Idx,Tile i×Bool)
    ∃ floor : ↥sites → ℝ,
      (∀ site:↥sites, 0 < floor site) ∧
      ∀ {ep : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {F₀:M→CriticalEmbedding.E (criticalDim n)}
        {amp:ℝ} (upd : NormalMeanChart (n:=n) S k F₀ ep amp) (V:Set Model) (_openV:IsOpen V) (_onD:V⊆upd.domain)
        (liftY:Model→X) (test:Model→S→L[ℝ]CriticalEmbedding.E k)
        (_rawOn:ContDiffOn ℝ ∞ (fun y:Model=>(liftY y,(test y,fderiv ℝ test y))) V)
        (_onto:∀ y∈V,Surjective (test y))
        (_undo:∀ y∈V,∃ u:CriticalEmbedding.E k≃L[ℝ]CriticalEmbedding.E k,
          (∀ v,upd.row y v=u (test y v)) ∧
          ∀ h v,v∈(test y).ker → fderiv ℝ upd.row y h v=u (fderiv ℝ test y h v)),
        let par := fun y:Model=>(liftY y,(test y,fderiv ℝ test y))
        ∀ (obs:Set Model) (_sub:obs⊆V)
          (_scan:MapsTo par obs
            (native_prepaid_signed_ray_collar Tile jg gm coords K C D₁ E₀ μ L
              i₀ l₀ compact cn cd ce epos resc bought).choose)
          (y:Model) (_hy:y∈obs)
          (site:↥sites) (_hs:par y∈tsupport (part site)),
          (∀ (t:↥(tags site)) (bit:Bool),
            let key := z t.val.val bit
            let lab := labelAt t.val.val bit
            let c := cells (addr bit) lab
            let center := centers (addr bit) lab.val
            let sign : ℝ := if bit then -1 else 1
            let radius := purchase.r (addr bit)
            let tests := Metric.ball key.val.2 radius
            let O := V∩par ⁻¹' region site
            let rawAt := fun y:Model=>((liftY y,key.val.2),(test y,fderiv ℝ test y))
            let inc := fun p:Model×NativeMarkSource 96 c.d=>(rawAt p.1,p.2)
            let guard := (Prod.fst ⁻¹' O)∩(inc ⁻¹' c.guard)
            let ξ := fun p=>center.chart (1,c.angle (inc p))
            let offset := fun y=>c.sectionPoint (rawAt y)
            IsOpen O ∧ y∈O ∧ O⊆V ∧
            IsOpen guard ∧ (y,offset y)∈guard ∧
            (∀ p∈guard,nativePhysicalPair jg (upd.metric p.1) coords (upd.row p.1) (fderiv ℝ upd.row p.1)
                (ξ p) (c.right (inc p)) (c.left (inc p)) =
              nativePhysicalPair jg (upd.metric p.1) coords (test p.1) (fderiv ℝ test p.1)
                (ξ p) (c.right (inc p)) (c.left (inc p)) ∧
              NativePhysicalSampleAt jg (upd.metric p.1) coords (upd.row p.1) (fderiv ℝ upd.row p.1)
                (ξ p) (c.right (inc p)) (c.left (inc p)) (c.hessian (inc p))) ∧
            NativeFiberSampling (μ i₀ sign lab.val.val c.d)
              (fun p=>nativePhysicalRatio jg (upd.metric p.1) coords (upd.row p.1)
                (fderiv ℝ upd.row p.1) (ξ p) (c.right (inc p)) (c.left (inc p)) (c.hessian (inc p)))
              y (offset y) guard (L i₀ sign lab.val.val c.d) c.scale c.constant c.cutoff ∧
              ContDiffOn ℝ ∞ offset O ∧
              (∀ x∈O,∀ a:ℝ,0<a → a≤radius → MapsTo (fun p=>(x,offset x+a • p)) (L i₀ sign lab.val.val c.d) guard) ∧
              ∀ x∈O,∀ v∈tests,∀ a:ℝ,0≤a → a≤radius → ∀ p∈L i₀ sign lab.val.val c.d,
                radius<c.sampledStress jg center.chart (rawAt x) v sign a p) ∧
          ∀ (v:S), v≠0 → v∈(upd.row y).ker →
            ∃ t:↥(tags site), ∀ bit:Bool, ∀ a:ℝ, 0≤a → a≤purchase.r (addr bit) →
              ∀ η∈L i₀ (if bit then (-1:ℝ) else 1) (labelAt t.val.val bit).val.val
                    (cells (addr bit) (labelAt t.val.val bit)).d,
                floor site * ‖v‖ <
                  (cells (addr bit) (labelAt t.val.val bit)).sampledStress jg
                    (centers (addr bit) (labelAt t.val.val bit).val).chart
                    (((par y).1, (z t.val.val bit).val.2), (par y).2)
                    v (if bit then -1 else 1) a η :=
  let templates := nativePairedMenu Tile jg gm coords K C D₁ E₀ μ L i₀ l₀
    compact cn cd ce epos resc bought
  let z := templates.anchor
  let labelAt := templates.labelAt
  let sites := templates.sites
  let tags := templates.tags
  let purchase := Classical.choice bought
  let centers := purchase.centers
  let cells := purchase.cell
  let addr := fun b:Bool=>(⟨i₀,l₀,b⟩:Σ i:Idx,Tile i×Bool)
  ⟨fun site =>
     (native_paired_owner_stress_floor
       (fun (t:↥(tags site)) (bit:Bool)=>(z t.val.val bit).val.2)
       (fun bit:Bool=>purchase.r (addr bit))
       (fun bit=>(purchase.radii (addr bit)).1)).choose,
   fun site =>
     (native_paired_owner_stress_floor
       (fun (t:↥(tags site)) (bit:Bool)=>(z t.val.val bit).val.2)
       (fun bit:Bool=>purchase.r (addr bit))
       (fun bit=>(purchase.radii (addr bit)).1)).choose_spec.1,
   fun {_ep _F₀ _amp} upd V openV onD liftY test rawOn onto undo obs sub scan y hy site hs =>
     let par := fun y:Model=>(liftY y,(test y,fderiv ℝ test y))
     ⟨fun t bit =>
       native_active_template_physical_family Tile jg gm gmPos coords K C D₁ E₀ μ L
         i₀ l₀ compact cn cd ce epos resc bought upd V openV onD liftY test rawOn onto undo
         site t bit y (sub hy) hs,
      fun v nv kv =>
       signed_margin_of_collar (upd.row y) (test y)
         (Exists.elim (undo y (sub hy)) fun u hu => ⟨u, hu.1⟩)
         (fun (t:↥(tags site)) (bit:Bool) => (z t.val.val bit).val.2)
         (fun bit:Bool => purchase.r (addr bit))
         (fun bit => (purchase.radii (addr bit)).1)
         (fun t bit => NativeMarkSource 96 (cells (addr bit) (labelAt t.val.val bit)).d)
         (fun t bit => L i₀ (if bit then (-1:ℝ) else 1) (labelAt t.val.val bit).val.val
           (cells (addr bit) (labelAt t.val.val bit)).d)
         (fun t bit =>
           (cells (addr bit) (labelAt t.val.val bit)).sampledStress jg
             (centers (addr bit) (labelAt t.val.val bit).val).chart
             (((par y).1, (z t.val.val bit).val.2), (par y).2))
         (fun t bit w m a η =>
           sampledStress_smul (cells (addr bit) (labelAt t.val.val bit)) jg
             (centers (addr bit) (labelAt t.val.val bit).val).chart
             (((par y).1, (z t.val.val bit).val.2), (par y).2) w m (if bit then (-1:ℝ) else 1) a η)
         (fun w nw kw =>
           (native_prepaid_signed_ray_collar Tile jg gm coords K C D₁ E₀ μ L
             i₀ l₀ compact cn cd ce epos resc bought).choose_spec.2.2 (par y) (scan hy) site hs w nw kw)
         (fun t bit w hw a ha ha_le η hη =>
           ((templates.info.2.2 site).2.2.2.2 t bit (par y) (templates.info.1 site hs)).2
             w hw a ha ha_le η hη)
         v nv kv⟩⟩

#print axioms native_prepaid_physical_signed_parameter_window

/-- Forget the quantitative coefficient while keeping the same
site, parameter set, and simultaneous sign pair. -/
theorem native_physical_signed_parameter_window
    {M : Type*} [TopologicalSpace M]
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
      ∀ h v,v∈(test y).ker → fderiv ℝ upd.row y h v=u (fderiv ℝ test y h v))
    (obs:Set Model) (sub:obs⊆V)
    (scan:MapsTo (fun y:Model=>(liftY y,(test y,fderiv ℝ test y))) obs
      (native_prepaid_signed_ray_collar Tile jg gm coords K C D₁ E₀ μ L
        i₀ l₀ compact cn cd ce epos resc bought).choose)
    (y:Model) (hy:y∈obs)
    (site:↥(nativePairedMenu Tile jg gm coords K C D₁ E₀ μ L i₀ l₀
      compact cn cd ce epos resc bought).sites)
    (hs:(liftY y,(test y,fderiv ℝ test y))∈tsupport ((nativePairedMenu Tile jg gm coords K C D₁ E₀ μ L i₀ l₀
      compact cn cd ce epos resc bought).part site)) :
    let templates := nativePairedMenu Tile jg gm coords K C D₁ E₀ μ L i₀ l₀
      compact cn cd ce epos resc bought
    let z := templates.anchor
    let labelAt := templates.labelAt
    let tags := templates.tags
    let region := templates.region
    let purchase := Classical.choice bought
    let centers := purchase.centers
    let cells := purchase.cell
    let addr := fun b:Bool=>(⟨i₀,l₀,b⟩:Σ i:Idx,Tile i×Bool)
    let par := fun y:Model=>(liftY y,(test y,fderiv ℝ test y))
    (∀ (t:↥(tags site)) (bit:Bool),
      let key := z t.val.val bit
      let lab := labelAt t.val.val bit
      let c := cells (addr bit) lab
      let center := centers (addr bit) lab.val
      let sign : ℝ := if bit then -1 else 1
      let radius := purchase.r (addr bit)
      let tests := Metric.ball key.val.2 radius
      let O := V∩par ⁻¹' region site
      let rawAt := fun y:Model=>((liftY y,key.val.2),(test y,fderiv ℝ test y))
      let inc := fun p:Model×NativeMarkSource 96 c.d=>(rawAt p.1,p.2)
      let guard := (Prod.fst ⁻¹' O)∩(inc ⁻¹' c.guard)
      let ξ := fun p=>center.chart (1,c.angle (inc p))
      let offset := fun y=>c.sectionPoint (rawAt y)
      IsOpen O ∧ y∈O ∧ O⊆V ∧
      IsOpen guard ∧ (y,offset y)∈guard ∧
      (∀ p∈guard,nativePhysicalPair jg (upd.metric p.1) coords (upd.row p.1) (fderiv ℝ upd.row p.1)
          (ξ p) (c.right (inc p)) (c.left (inc p)) =
        nativePhysicalPair jg (upd.metric p.1) coords (test p.1) (fderiv ℝ test p.1)
          (ξ p) (c.right (inc p)) (c.left (inc p)) ∧
        NativePhysicalSampleAt jg (upd.metric p.1) coords (upd.row p.1) (fderiv ℝ upd.row p.1)
          (ξ p) (c.right (inc p)) (c.left (inc p)) (c.hessian (inc p))) ∧
      NativeFiberSampling (μ i₀ sign lab.val.val c.d)
        (fun p=>nativePhysicalRatio jg (upd.metric p.1) coords (upd.row p.1)
          (fderiv ℝ upd.row p.1) (ξ p) (c.right (inc p)) (c.left (inc p)) (c.hessian (inc p)))
        y (offset y) guard (L i₀ sign lab.val.val c.d) c.scale c.constant c.cutoff ∧
        ContDiffOn ℝ ∞ offset O ∧
        (∀ x∈O,∀ a:ℝ,0<a → a≤radius → MapsTo (fun p=>(x,offset x+a • p)) (L i₀ sign lab.val.val c.d) guard) ∧
        ∀ x∈O,∀ v∈tests,∀ a:ℝ,0≤a → a≤radius → ∀ p∈L i₀ sign lab.val.val c.d,
          radius<c.sampledStress jg center.chart (rawAt x) v sign a p) ∧
    ∀ (v:S), v≠0 → v∈(upd.row y).ker →
      ∃ t:↥(tags site), ∀ bit:Bool, ∀ a:ℝ, 0≤a → a≤purchase.r (addr bit) →
        ∀ η∈L i₀ (if bit then (-1:ℝ) else 1) (labelAt t.val.val bit).val.val
              (cells (addr bit) (labelAt t.val.val bit)).d,
          0 < (cells (addr bit) (labelAt t.val.val bit)).sampledStress jg
                (centers (addr bit) (labelAt t.val.val bit).val).chart
                (((par y).1, (z t.val.val bit).val.2), (par y).2)
                v (if bit then -1 else 1) a η :=
  Exists.elim
    (native_prepaid_physical_signed_parameter_window (M:=M) Tile jg gm gmPos coords K C D₁ E₀ μ L
      i₀ l₀ compact cn cd ce epos resc bought)
    fun floor hfloor =>
      let receipt := hfloor.2 upd V openV onD liftY test rawOn onto undo obs sub scan y hy site hs
      ⟨receipt.1, fun v nv kv =>
        (receipt.2 v nv kv).imp fun t ht bit a ha hrad η hη =>
          (mul_nonneg (hfloor.1 site).le (norm_nonneg v)).trans_lt (ht bit a ha hrad η hη)⟩

#print axioms native_physical_signed_parameter_window

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
