import CriticalEmbedding.Installation.TerminalPairedParameters
import CriticalEmbedding.Installation.TerminalPhysicalOwnerWindows

/-!
# Signed sampling on the actual parameter neighborhood

Store the two labels with the finite partition they determine. Every
later use of the local centers, radii and supports then refers to the
same selection. The kernel-ray collar is chosen before the updated
normal chart.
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

/-- A finite menu over a parameter graph, with one anchor and one cell
label for each sign of an energy test. The same tag works for both signs. -/
structure SignedParameterMenu {T S : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    (graph : Set (T × S)) (Z Label : Bool → Type*)
    (owns : ↥graph → ∀ b,Z b → Label b → Prop)
    (window : ∀ b,Z b → Set T) (test : ∀ b,Z b → Set S)
    (useAt : ∀ b,Z b → Label b → T → Prop) where
  anchor : ↥graph → ∀ b,Z b
  labelAt : ↥graph → ∀ b,Label b
  assigned : ∀ t b, owns t b (anchor t b) (labelAt t b)
  sites : Finset (↥(Prod.fst '' graph))
  tags : ∀ p:↥sites, Finset {t:↥graph //
    p.val.val∈window false (anchor t false) ∩ window true (anchor t true)}
  region : ↥sites → Set T
  part : SmoothPartitionOfUnity (↥sites) 𝓘(ℝ,T) T (Prod.fst '' graph)
  info : part.IsSubordinate region ∧
    (∀ x∈Prod.fst '' graph,∃ p:↥sites,x∈region p) ∧ ∀ p:↥sites,
      IsOpen (region p) ∧ p.val.val∈region p ∧ (tags p).Nonempty ∧
      (∀ q∈graph,q.1∈region p → ∃ t:↥(tags p),∀ b:Bool,q.2∈test b (anchor t.val.val b)) ∧
      ∀ (t:↥(tags p)) (b:Bool) w,w∈region p →
        useAt b (anchor t.val.val b) (labelAt t.val.val b) w

variable {n : ℕ}
local notation "Model" => CriticalEmbedding.E n

/-- Choose the paired menu once from the compact graph and the
pre-existing book of signed cells. -/
def nativePairedMenu
    {Idx X S : Type*} {k : ℕ} (Tile : Idx→Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (jg : S≃ₗ[ℝ]SymmetricSquare Model) (gm : S≃L[ℝ]StrongDual ℝ S)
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
  let Addr := Σ i:Idx,Tile i×Bool
  let addr := fun b:Bool => (⟨i₀,l₀,b⟩:Addr)
  let sel := Classical.choice bought
  let ζ := min sel.ρ sel.δ / 2
  let Par := X×((S→L[ℝ]CriticalEmbedding.E k)×(Model→L[ℝ]S→L[ℝ]CriticalEmbedding.E k))
  let graph := {w:Par×S | ∃ h:w.1.1∈K i₀ l₀,E₀ i₀ l₀ (⟨w.1.1,h⟩,w.2)=1 ∧ w.1.2.1 w.2=0 ∧
    ‖w.1.2.1-C i₀ w.1.1‖≤ζ ∧ ‖w.1.2.2-D₁ i₀ w.1.1‖≤ζ}
  let Z := fun _ : Bool => ↥(signedUnitShell (K i₀ l₀) (C i₀) (E₀ i₀ l₀))
  let Lab := fun b => ↥(sel.labels (addr b))
  let owns := fun (u:↥graph) (b:Bool) (z:Z b) (l:Lab b) =>
    z∈sel.U (addr b) l ∧ z.val.1=u.val.1.1
  let window := fun (b:Bool) (z:Z b) => {w:Par | Dist.dist w.1 z.val.1<sel.r (addr b) ∧
    ‖w.2.1-C i₀ z.val.1‖<sel.r (addr b) ∧ ‖w.2.2-D₁ i₀ z.val.1‖<sel.r (addr b)}
  let tests := fun (b:Bool) (z:Z b) => Metric.ball z.val.2 (sel.r (addr b))
  let useAt := fun (b:Bool) (z:Z b) (l:Lab b) (w:Par) =>
    let cell := sel.cell (addr b) l
    let center := sel.centers (addr b) l.val
    let sign := if b then (-1:ℝ) else 1
    let law := μ i₀ sign l.val.val cell.d
    let body := L i₀ sign l.val.val cell.d
    let r := sel.r (addr b)
    cell.works jg gm coords center law body ((w.1,z.val.2),w.2) ∧
      ∀ v∈tests b z,∀ a:ℝ,0≤a → a≤r → ∀ t∈body,
        r < cell.sampledStress jg center.chart ((w.1,z.val.2),w.2) v sign a t
  Classical.choice (show Nonempty (SignedParameterMenu graph Z Lab owns window tests useAt) from by
    obtain ⟨anchors,labels,assigned,sites,tags,region,part,info⟩ :=
      native_paired_templates_of_same_book Tile jg gm coords K C D₁ E₀ μ L i₀ l₀
        compact cn cd ce epos resc bought
    exact ⟨⟨anchors,labels,assigned,sites,tags,region,part,info⟩⟩)

#print axioms nativePairedMenu

/-- The projection of bad sphere points is closed. Its complement
supplies a common collar for all active signed pairs. -/
theorem native_prepaid_signed_ray_collar
    {Idx X S : Type*} {k : ℕ} (Tile : Idx→Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (jg : S≃ₗ[ℝ]SymmetricSquare Model) (gm : S≃L[ℝ]StrongDual ℝ S)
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
  ∃ pad : Set (X×((S→L[ℝ]CriticalEmbedding.E k)×(Model→L[ℝ]S→L[ℝ]CriticalEmbedding.E k))),
    let templates := nativePairedMenu Tile jg gm coords K C D₁ E₀ μ L i₀ l₀
      compact cn cd ce epos resc bought
    let z := templates.anchor
    let sites := templates.sites
    let tags := templates.tags
    let part := templates.part
    let prices := (Classical.choice bought)
    let ζ := min prices.ρ prices.δ / 2
    let rad := prices.r
    let addr := fun b:Bool=>(⟨i₀,l₀,b⟩:Σ i:Idx,Tile i×Bool)
    let tests := fun (site:↥sites) (tag:↥(tags site)) (bit:Bool) =>
      Metric.ball (z tag.val.val bit).val.2 (rad (addr bit))
    let Par := X×((S→L[ℝ]CriticalEmbedding.E k)×(Model→L[ℝ]S→L[ℝ]CriticalEmbedding.E k))
    let graph := {q:Par×S | ∃ h:q.1.1∈K i₀ l₀,E₀ i₀ l₀ (⟨q.1.1,h⟩,q.2)=1 ∧ q.1.2.1 q.2=0 ∧
      ‖q.1.2.1-C i₀ q.1.1‖≤ζ ∧ ‖q.1.2.2-D₁ i₀ q.1.1‖≤ζ}
    let bases := Prod.fst '' graph
    IsCompact pad ∧ bases⊆interior pad ∧
      ∀ w∈pad,∀ site:↥sites,w∈tsupport (part site) →
        ∀ v:S,v≠0 → w.2.1 v=0 → ∃ (tag:↥(tags site)) (a:ℝ),
          0<a ∧ ∀ bit:Bool,a • v∈tests site tag bit := by
    let templates := nativePairedMenu Tile jg gm coords K C D₁ E₀ μ L i₀ l₀
      compact cn cd ce epos resc bought
    let z := templates.anchor
    let sites := templates.sites
    let tags := templates.tags
    let part := templates.part
    let info := templates.info
    let prices := (Classical.choice bought)
    let ζ := min prices.ρ prices.δ / 2
    let rad := prices.r
    let addr := fun b:Bool=>(⟨i₀,l₀,b⟩:Σ i:Idx,Tile i×Bool)
    let tests := fun (site:↥sites) (tag:↥(tags site)) (bit:Bool) =>
      Metric.ball (z tag.val.val bit).val.2 (rad (addr bit))
    let Par := X×((S→L[ℝ]CriticalEmbedding.E k)×(Model→L[ℝ]S→L[ℝ]CriticalEmbedding.E k))
    let graph := {q:Par×S | ∃ h:q.1.1∈K i₀ l₀,E₀ i₀ l₀ (⟨q.1.1,h⟩,q.2)=1 ∧ q.1.2.1 q.2=0 ∧
      ‖q.1.2.1-C i₀ q.1.1‖≤ζ ∧ ‖q.1.2.2-D₁ i₀ q.1.1‖≤ζ}
    let bases := Prod.fst '' graph
    classical
    have compactBases : IsCompact bases :=
      (native_parameter_kernel_graph (K i₀ l₀) compact (C i₀) (D₁ i₀) cn cd
        (E₀ i₀ l₀) ce epos resc ζ).image continuous_fst
    refine native_signed_ray_collar_of_cover (T:=Par) (S:=S) (N:=CriticalEmbedding.E k)
      (Idx:=↥sites) (Tag:=fun site => ↥(tags site)) bases compactBases
      (fun w => w.2.1) (continuous_fst.comp continuous_snd)
      (fun site => tsupport (part site)) (fun site => isClosed_tsupport _)
      tests (fun _ _ _ => Metric.isOpen_ball) ?_
    rintro w ⟨⟨w',v₀⟩,⟨hk,_,_,valFit,jetFit⟩,eq⟩ site atSupport v nz ker
    change w'=w at eq
    subst w'
    change w.2.1 v=0 at ker
    let valE := E₀ i₀ l₀ (⟨w.1,hk⟩,v)
    let a := (Real.sqrt valE)⁻¹
    have hE : 0<valE := epos ⟨w.1,hk⟩ v nz
    have hroot := Real.sqrt_pos.mpr hE
    have ha : 0<a := inv_pos.mpr hroot
    have unit : E₀ i₀ l₀ (⟨w.1,hk⟩,a • v)=1 := by
      rw [resc]
      change a*a*valE=1
      calc
        _ = a^2*(Real.sqrt valE)^2 := by rw [pow_two a,Real.sq_sqrt hE.le]
        _ = (a*Real.sqrt valE)^2 := (mul_pow _ _ 2).symm
        _ = 1 := by rw [show a*Real.sqrt valE=1 from inv_mul_cancel₀ hroot.ne',one_pow]
    have scaled : w.2.1 (a • v)=0 := by simp only [map_smul,ker,smul_zero]
    have hit : (w,a • v)∈graph := ⟨hk,unit,scaled,valFit,jetFit⟩
    obtain ⟨t,matchAt⟩ := (info.2.2 site).2.2.2.1 (w,a • v) hit (info.1 site atSupport)
    exact ⟨t,a,ha,matchAt⟩

#print axioms native_prepaid_signed_ray_collar

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
