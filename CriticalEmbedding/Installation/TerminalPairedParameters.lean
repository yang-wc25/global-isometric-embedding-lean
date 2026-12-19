import CriticalEmbedding.Installation.TerminalSignedCells
import CriticalEmbedding.Installation.TerminalPerturbedShell
import CriticalEmbedding.Installation.TerminalParameterMasks
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# A single finite cover for both signs of a perturbed stress

The compact graph of perturbed rows determines a finite set of base
windows, each with finitely many pairs of signed tests. On the support
of each partition function, a single positive rescaling of every
nonzero kernel vector belongs to both tests of some pair. This persists
on a compact neighborhood selected before taking any spatial section.
-/

noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency true

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Filter Function Module MeasureTheory Measure Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.Phase1 CriticalEmbedding.Coefficients.Continuation
open scoped Classical ContDiff Topology Matrix.Norms.Elementwise InnerProductSpace ENNReal

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ}
local notation "Model" => CriticalEmbedding.E n

private theorem open_parameter_box {A B H : Type*} [PseudoMetricSpace A]
    [SeminormedAddCommGroup B] [SeminormedAddCommGroup H] (a : A) (b : B) (h : H) (r : ℝ) :
    IsOpen {w : A × (B × H) | Dist.dist w.1 a < r ∧ ‖w.2.1-b‖ < r ∧ ‖w.2.2-h‖ < r} :=
  (isOpen_lt (continuous_fst.dist continuous_const) continuous_const).inter
    ((isOpen_lt ((continuous_fst.comp continuous_snd).sub continuous_const).norm continuous_const).inter
     (isOpen_lt ((continuous_snd.comp continuous_snd).sub continuous_const).norm continuous_const))

/-- The center is fixed while the row, its first derivative, and the
stress test vary in open sets. -/
theorem native_early_open_signed_owner
    {P X S N : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    (jg : S≃ₗ[ℝ] SymmetricSquare Model) (gm : S≃L[ℝ] StrongDual ℝ S)
    (e : Module.Basis (Fin n) ℝ Model) (K : P→Set X) (C : P→X→S→L[ℝ]N)
    (D₁ : P→X→Model→L[ℝ]S→L[ℝ]N) (E₀ : ∀ i,(↥(K i))×S→ℝ) (sg : P→ℝ)
    (μ : ∀ i:P,X×S→∀ d,Measure (NativeMarkSource 96 d))
    (L : ∀ i:P,X×S→∀ d,Set (NativeMarkSource 96 d))
    (bought : NativeSignedUnitCellBook jg gm e K C D₁ E₀ sg μ L) (i:P) :
    let B := fun k => {z:X×S | ∃ h:z.1∈K k,E₀ k (⟨z.1,h⟩,z.2)=1 ∧ C k z.1 z.2=0}
    let centers := (Classical.choice bought).centers
    let labels := (Classical.choice bought).labels
    let cell := (Classical.choice bought).cell
    let prices := (Classical.choice bought)
    let ρ := prices.ρ
    let δ := prices.δ
    let U := prices.U
    let r := prices.r
    let Par := X×((S→L[ℝ]N)×(Model→L[ℝ]S→L[ℝ]N))
    ∀ (p:Par) (hk:p.1∈K i) (v:S),p.2.1 v=0 → E₀ i (⟨p.1,hk⟩,v)=1 →
      ‖p.2.1-C i p.1‖≤min ρ δ/2 → ‖p.2.2-D₁ i p.1‖≤min ρ δ/2 →
      ∃ (z:↥(B i)) (l:↥(labels i)),z∈U i l ∧ z.val.1=p.1 ∧
        let O := {w:Par | Dist.dist w.1 z.val.1<r i ∧
          ‖w.2.1-C i z.val.1‖<r i ∧ ‖w.2.2-D₁ i z.val.1‖<r i}
        let testSet := Metric.ball z.val.2 (r i)
        let c := cell i l
        let a := centers i l.val
        IsOpen O ∧ p∈O ∧ IsOpen testSet ∧ v∈testSet ∧ ∀ w∈O,
          c.works jg gm e a (μ i l.val.val c.d) (L i l.val.val c.d) ((w.1,z.val.2),w.2) ∧
          ∀ v'∈testSet,∀ b:ℝ,0≤b → b≤r i → ∀ t∈L i l.val.val c.d,
            r i<c.sampledStress jg a.chart ((w.1,z.val.2),w.2) v' (sg i) b t := by
  intro B centers labels cell prices ρ δ U r Par p hk v ker unit closeF closeD
  have hp : 0<min ρ δ := lt_min prices.hρ prices.hδ
  have smaller := half_lt_self hp
  obtain ⟨z,l,owner,zx,_,nearV,nearF,nearD,_,_⟩ :=
    prices.recover i p.1 hk p.2.1 p.2.2 v ker unit
      (closeF.trans_lt smaller) ((closeD.trans_lt smaller).trans_le (min_le_left _ _))
  refine ⟨z,l,owner,zx,?_⟩
  intro O testSet c a
  have rp := (prices.radii i).1
  have op : IsOpen O := open_parameter_box z.val.1 (C i z.val.1) (D₁ i z.val.1) (r i)
  refine ⟨op,⟨by simpa only [zx,dist_self] using rp,nearF,nearD⟩,Metric.isOpen_ball,?_,?_⟩
  · simpa only [testSet,Metric.mem_ball,dist_eq_norm] using nearV
  · intro w hw
    have keyDist : Dist.dist (w.1,z.val.2) z.val≤r i := by
      rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
      exact hw.1.le
    have use := (prices.windows i l).2.2.2 z owner
      (w.1,z.val.2) keyDist w.2.1 hw.2.1.le w.2.2 hw.2.2.le
    have sameSign : |sg i-sg i|≤r i := by simpa only [sub_self,abs_zero] using rp.le
    refine ⟨(use z.val.2 (by simpa only [sub_self,norm_zero] using rp.le) (sg i) sameSign).1,?_⟩
    intro v' hv
    have vv : ‖v'-z.val.2‖<r i := by simpa only [testSet,Metric.mem_ball,dist_eq_norm] using hv
    exact (use v' vv.le (sg i) sameSign).2

#print axioms native_early_open_signed_owner

/-- First take a finite family on each fiber, then a finite cover
of the projection. Empty parameter spaces are allowed. -/
theorem native_early_paired_parameter_windows
    {P S A : Type*} [TopologicalSpace P] [T2Space P] [TopologicalSpace S]
    (graph : Set (P×S)) (cg : IsCompact graph)
    (O : A→Bool→Set P) (tests : A→Bool→Set S)
    (openO : ∀ a b,IsOpen (O a b)) (openTests : ∀ a b,IsOpen (tests a b))
    (hit : ∀ q∈graph,∃ a:A,∀ b:Bool,q.1∈O a b ∧ q.2∈tests a b) :
    let bases := Prod.fst '' graph
    let both := fun a:A => O a false ∩ O a true
    ∃ sites : Finset (↥bases), ∃ tags : ∀ p:↥sites,Finset {a:A // p.val.val∈both a},
      ∃ W : ↥sites→Set P,
        (∀ p,IsOpen (W p) ∧ p.val.val∈W p ∧ (tags p).Nonempty ∧
          (∀ t:↥(tags p),∀ b:Bool,W p⊆O t.val.val b) ∧
          ∀ q∈graph,q.1∈W p → ∃ t:↥(tags p),∀ b:Bool,q.2∈tests t.val.val b) ∧
        ∀ x∈bases,∃ p:↥sites,x∈W p := by
  classical
  intro bases both
  let tube := fun a:A => both a ×ˢ (tests a false ∩ tests a true)
  have openBoth (a:A) : IsOpen (both a) := (openO a false).inter (openO a true)
  have openTube (a:A) : IsOpen (tube a) :=
    (openBoth a).prod ((openTests a false).inter (openTests a true))
  have touch (p:↥bases) (q:P×S) (hq:q∈graph) (eq:q.1=p.val) :
      ∃ a:A,p.val∈both a ∧ q∈tube a := by
    obtain ⟨a,ha⟩ := hit q hq
    have hboth : q.1∈both a := ⟨(ha false).1,(ha true).1⟩
    exact ⟨a,eq ▸ hboth,hboth,(ha false).2,(ha true).2⟩
  choose tags W op here inside allTests using fun p:↥bases =>
    native_common_menu_window_of_compact_tests cg p.val both openBoth tube openTube (touch p)
  obtain ⟨sites,cover⟩ := (cg.image continuous_fst).elim_finite_subcover W op
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,here ⟨x,hx⟩⟩)
  refine ⟨sites,fun p=>tags p.val,fun p=>W p.val,?_,?_⟩
  · intro p
    have nonempty : (tags p.val).Nonempty := by
      obtain ⟨q,hq,eq⟩ := p.val.property
      obtain ⟨t,_⟩ := allTests p.val q hq (eq.symm ▸ here p.val)
      exact ⟨t.val,t.property⟩
    refine ⟨op p.val,here p.val,nonempty,?_,?_⟩
    · intro t bit x hx
      have active := inside p.val t hx
      cases bit with
      | false => exact active.1
      | true => exact active.2
    · intro q hq hW
      obtain ⟨t,ht⟩ := allTests p.val q hq hW
      refine ⟨t,?_⟩
      intro bit
      cases bit with
      | false => exact ht.2.1
      | true => exact ht.2.2
  · intro x hx
    obtain ⟨p,hp⟩ := mem_iUnion.mp (cover hx)
    obtain ⟨hps,active⟩ := mem_iUnion.mp hp
    exact ⟨⟨p,hps⟩,active⟩

#print axioms native_early_paired_parameter_windows

theorem native_parameter_kernel_graph
    {X S N : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    (K : Set X) (compact : IsCompact K) (C : X→S→L[ℝ]N)
    (D₁ : X→Model→L[ℝ]S→L[ℝ]N) (hc : ContinuousOn C K) (hd : ContinuousOn D₁ K)
    (E₀ : ↥K×S→ℝ) (ce : Continuous E₀) (pos : ∀ k v,v≠0→0<E₀ (k,v))
    (scale : ∀ k v (t:ℝ),E₀ (k,t•v)=t*t*E₀ (k,v)) (r : ℝ) :
    let Par := X×((S→L[ℝ]N)×(Model→L[ℝ]S→L[ℝ]N))
    let graph := {q:Par×S | ∃ hk:q.1.1∈K,E₀ (⟨q.1.1,hk⟩,q.2)=1 ∧ q.1.2.1 q.2=0 ∧
      ‖q.1.2.1-C q.1.1‖≤r ∧ ‖q.1.2.2-D₁ q.1.1‖≤r}
    IsCompact graph := by
  intro Par graph
  let shuffle := fun w:(X×S)×((S→L[ℝ]N)×(Model→L[ℝ]S→L[ℝ]N)) => ((w.1.1,w.2),w.1.2)
  have cSh : Continuous shuffle :=
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk (continuous_snd.comp continuous_fst)
  have orig := native_early_perturbed_unit_graph (V:=Model) K compact C D₁ hc hd E₀ ce pos scale r
  have eq : shuffle '' {p : (X×S)×((S→L[ℝ]N)×(Model→L[ℝ]S→L[ℝ]N)) |
      ∃ hk : p.1.1∈K,E₀ (⟨p.1.1,hk⟩,p.1.2)=1 ∧ p.2.1 p.1.2=0 ∧
        ‖p.2.1-C p.1.1‖≤r ∧ ‖p.2.2-D₁ p.1.1‖≤r} = graph := by
    ext q
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact hw
    · intro h
      exact ⟨((q.1.1,q.2),q.1.2),h,rfl⟩
  exact eq ▸ orig.image cSh

#print axioms native_parameter_kernel_graph

theorem native_same_book_parameter_partition_prices
    {X S N : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    (K : Set X) (compact : IsCompact K) (C : X→S→L[ℝ]N)
    (D₁ : X→Model→L[ℝ]S→L[ℝ]N) (hc : ContinuousOn C K) (hd : ContinuousOn D₁ K)
    (E₀ : ↥K×S→ℝ) (ce : Continuous E₀) (pos : ∀ k v,v≠0→0<E₀ (k,v))
    (scale : ∀ k v (t:ℝ),E₀ (k,t•v)=t*t*E₀ (k,v)) (r : ℝ) :
    let Par := X×((S→L[ℝ]N)×(Model→L[ℝ]S→L[ℝ]N))
    let graph := {q:Par×S | ∃ hk:q.1.1∈K,E₀ (⟨q.1.1,hk⟩,q.2)=1 ∧ q.1.2.1 q.2=0 ∧
      ‖q.1.2.1-C q.1.1‖≤r ∧ ‖q.1.2.2-D₁ q.1.1‖≤r}
    ∀ {Tag : Type*} [Fintype Tag] (part : SmoothPartitionOfUnity Tag 𝓘(ℝ,Par) Par (Prod.fst '' graph)),
      native_parameter_partition_prices (n:=n) part := by
  intro Par graph Tag instTag part
  apply native_parameter_partition_prices_of_compact part
  exact (native_parameter_kernel_graph K compact C D₁ hc hd E₀ ce pos scale r).image continuous_fst

#print axioms native_same_book_parameter_partition_prices

private theorem partition_on_compact_parameters {T Site : Type*}
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    {K : Set T} (compact : IsCompact K) (U : Site → Set T) (op : ∀ i,IsOpen (U i))
    (hit : ∀ x∈K, ∃ i, x∈U i) :
    ∃ part : SmoothPartitionOfUnity Site 𝓘(ℝ,T) T K,part.IsSubordinate U :=
  SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,T) compact.isClosed U op
    (fun x hx => mem_iUnion.mpr (hit x hx))

theorem native_paired_templates_of_same_book
    {Idx X S N : Type*} (Tile : Idx→Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    (jg : S≃ₗ[ℝ] SymmetricSquare Model) (gm : S≃L[ℝ] StrongDual ℝ S)
    (e : Module.Basis (Fin n) ℝ Model) (K : ∀ i,Tile i→Set X) (C : Idx→X→S→L[ℝ]N)
    (D₁ : Idx→X→Model→L[ℝ]S→L[ℝ]N) (E₀ : ∀ i l,(↥(K i l))×S→ℝ)
    (μ : Idx→ℝ→X×S→∀ d,Measure (NativeMarkSource 96 d))
    (L : Idx→ℝ→X×S→∀ d,Set (NativeMarkSource 96 d))
    (i₀:Idx) (l₀:Tile i₀) (compact : IsCompact (K i₀ l₀))
    (hc : ContinuousOn (C i₀) (K i₀ l₀)) (hd : ContinuousOn (D₁ i₀) (K i₀ l₀))
    (ce : Continuous (E₀ i₀ l₀)) (pos : ∀ k v,v≠0→0<E₀ i₀ l₀ (k,v))
    (scale : ∀ k v (r:ℝ),E₀ i₀ l₀ (k,r•v)=r*r*E₀ i₀ l₀ (k,v)) :
    let P := Σ i:Idx,Tile i×Bool
    let sg := fun p:P => if p.2.2 then (-1:ℝ) else 1
    let addr := fun b:Bool => (⟨i₀,l₀,b⟩:P)
    ∀ bought : NativeSignedUnitCellBook jg gm e (fun p:P=>K p.1 p.2.1) (fun p=>C p.1)
      (fun p=>D₁ p.1) (fun p=>E₀ p.1 p.2.1) sg (fun p=>μ p.1 (sg p)) (fun p=>L p.1 (sg p)),
    let B := fun p:P => {z:X×S | ∃ h:z.1∈K p.1 p.2.1,E₀ p.1 p.2.1 (⟨z.1,h⟩,z.2)=1 ∧ C p.1 z.1 z.2=0}
    let centers := (Classical.choice bought).centers
    let labs := (Classical.choice bought).labels
    let cells := (Classical.choice bought).cell
    let prices := (Classical.choice bought)
    let ρ := prices.ρ
    let δ := prices.δ
    let U := prices.U
    let r := prices.r
    let Par := X×((S→L[ℝ]N)×(Model→L[ℝ]S→L[ℝ]N))
    let graph := {q:Par×S | ∃ hk:q.1.1∈K i₀ l₀,E₀ i₀ l₀ (⟨q.1.1,hk⟩,q.2)=1 ∧ q.1.2.1 q.2=0 ∧
      ‖q.1.2.1-C i₀ q.1.1‖≤min ρ δ/2 ∧ ‖q.1.2.2-D₁ i₀ q.1.1‖≤min ρ δ/2}
    let bases := Prod.fst '' graph
    ∃ (z:∀ t:↥graph,∀ b:Bool,↥(B (addr b))) (l:∀ t:↥graph,∀ b:Bool,↥(labs (addr b))),
      (∀ t b,z t b∈U (addr b) (l t b) ∧ (z t b).val.1=t.val.1.1) ∧
      let O := fun (t:↥graph) (b:Bool) => {w:Par | Dist.dist w.1 (z t b).val.1<r (addr b) ∧
        ‖w.2.1-C i₀ (z t b).val.1‖<r (addr b) ∧ ‖w.2.2-D₁ i₀ (z t b).val.1‖<r (addr b)}
      let tests := fun (t:↥graph) (b:Bool) => Metric.ball (z t b).val.2 (r (addr b))
      ∃ sites : Finset (↥bases), ∃ tags : ∀ p:↥sites,Finset {t:↥graph // p.val.val∈O t false ∩ O t true},
        ∃ (W:↥sites→Set Par) (part:SmoothPartitionOfUnity (↥sites) 𝓘(ℝ,Par) Par bases),
          part.IsSubordinate W ∧ (∀ x∈bases,∃ p:↥sites,x∈W p) ∧ ∀ p:↥sites,
            IsOpen (W p) ∧ p.val.val∈W p ∧ (tags p).Nonempty ∧
            (∀ q∈graph,q.1∈W p → ∃ t:↥(tags p),∀ b:Bool,q.2∈tests t.val.val b) ∧
            ∀ (t:↥(tags p)) (b:Bool) w,w∈W p →
              let key := z t.val.val b
              let lab := l t.val.val b
              let c := cells (addr b) lab
              let a := centers (addr b) lab.val
              let law := μ i₀ (sg (addr b)) lab.val.val c.d
              let body := L i₀ (sg (addr b)) lab.val.val c.d
              c.works jg gm e a law body ((w.1,key.val.2),w.2) ∧
              ∀ v∈tests t.val.val b,∀ t₀:ℝ,0≤t₀ → t₀≤r (addr b) → ∀ u∈body,
                r (addr b)<c.sampledStress jg a.chart ((w.1,key.val.2),w.2) v (sg (addr b)) t₀ u := by
  classical
  intro P sg addr bought B centers labs cells prices ρ δ U r Par graph bases
  have compactGraph : IsCompact graph :=
    native_parameter_kernel_graph (K i₀ l₀) compact (C i₀) (D₁ i₀) hc hd
      (E₀ i₀ l₀) ce pos scale (min ρ δ/2)
  have takeOwner (t:↥graph) (b:Bool) :=
    let hraw : ∃ hk:t.val.1.1∈K i₀ l₀,E₀ i₀ l₀ (⟨t.val.1.1,hk⟩,t.val.2)=1 ∧ t.val.1.2.1 t.val.2=0 ∧
        ‖t.val.1.2.1-C i₀ t.val.1.1‖≤min ρ δ/2 ∧ ‖t.val.1.2.2-D₁ i₀ t.val.1.1‖≤min ρ δ/2 := t.property
    let hk := hraw.choose
    let factsAt := hraw.choose_spec
    native_early_open_signed_owner jg gm e (fun p:P=>K p.1 p.2.1) (fun p=>C p.1)
      (fun p=>D₁ p.1) (fun p=>E₀ p.1 p.2.1) sg (fun p=>μ p.1 (sg p)) (fun p=>L p.1 (sg p))
      bought (addr b) t.val.1 hk t.val.2 factsAt.2.1 factsAt.1 factsAt.2.2.1 factsAt.2.2.2
  choose z l owner zx properties using takeOwner
  refine ⟨z,l,fun t b=>⟨owner t b,zx t b⟩,?_⟩
  intro O tests
  have hit (q:Par×S) (hq:q∈graph) : ∃ t:↥graph,∀ b:Bool,q.1∈O t b ∧ q.2∈tests t b :=
    ⟨⟨q,hq⟩,fun b=>⟨(properties ⟨q,hq⟩ b).2.1,(properties ⟨q,hq⟩ b).2.2.2.1⟩⟩
  obtain ⟨sites,tags,W,info,covered⟩ := native_early_paired_parameter_windows graph compactGraph O tests
    (fun t b=>(properties t b).1) (fun t b=>(properties t b).2.2.1) hit
  obtain ⟨part,subPart⟩ := partition_on_compact_parameters (T:=Par) (K:=bases)
    (compactGraph.image continuous_fst) W (fun p=>(info p).1) covered
  refine ⟨sites,tags,W,part,subPart,covered,?_⟩
  intro p
  obtain ⟨op,mid,alive,access,matchAt⟩ := info p
  refine ⟨op,mid,alive,matchAt,?_⟩
  intro t b w hw
  exact (properties t.val.val b).2.2.2.2 w (access t b hw)

#print axioms native_paired_templates_of_same_book

/-- Kernel rays meeting an open family form an open condition on the
operator. This also covers the case of an injective operator. -/
theorem native_open_kernel_stress_rays
    {S N Idx : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [NormedSpace ℝ N] (tests:Idx→Set S) (opened:∀ i,IsOpen (tests i)) :
    ∃ safe:Set (S→L[ℝ]N),IsOpen safe ∧ ∀ F:S→L[ℝ]N,
      F∈safe ↔ ∀ v:S,v≠0 → F v=0 → ∃ (i:Idx) (a:ℝ),0<a ∧ a • v∈tests i := by
  classical
  let cone := ⋃ (i:Idx) (a:↥(Ioi (0:ℝ))),(fun v:S=>(a:ℝ) • v) ⁻¹' tests i
  have openCone : IsOpen cone := isOpen_iUnion fun i => isOpen_iUnion fun a =>
    (opened i).preimage (continuous_const.smul continuous_id)
  let sphere := Metric.sphere (0:S) 1
  let _ : CompactSpace (↥sphere) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let ev := fun p:(S→L[ℝ]N)×(↥sphere) => p.1 (p.2:S)
  have ce : Continuous ev := continuous_fst.clm_apply (continuous_subtype_val.comp continuous_snd)
  let bad := {p:(S→L[ℝ]N)×(↥sphere) | ev p=0 ∧ (p.2:S)∉cone}
  have cb : IsClosed bad := (isClosed_eq ce continuous_const).inter
    (openCone.isClosed_compl.preimage (continuous_subtype_val.comp continuous_snd))
  let safe := (Prod.fst '' bad)ᶜ
  refine ⟨safe,(isClosedMap_fst_of_compactSpace bad cb).isOpen_compl,?_⟩
  intro F
  constructor
  · intro h v nz ker
    let u := ‖v‖⁻¹ • v
    have hn := norm_pos_iff.mpr nz
    have one : ‖u‖=1 := by rw [show u=‖v‖⁻¹ • v from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
    have member : u∈sphere := by simpa only [sphere,Metric.mem_sphere,dist_zero_right] using one
    have ku : F u=0 := by simp only [u,map_smul,ker,smul_zero]
    have uc : u∈cone := by
      by_contra miss
      exact h ⟨(F,⟨u,member⟩),⟨ku,miss⟩,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp uc
    obtain ⟨a,ha⟩ := mem_iUnion.mp hi
    refine ⟨i,a.val*‖v‖⁻¹,mul_pos a.property (inv_pos.mpr hn),?_⟩
    change a.val • u∈tests i at ha
    simpa only [u,smul_smul] using ha
  · rintro covers ⟨⟨F',v⟩,⟨kv,miss⟩,eq⟩
    change F'=F at eq
    subst F'
    have hv : ‖(v:S)‖=1 := by
      simpa only [sphere,Metric.mem_sphere,dist_zero_right] using v.property
    have nv : (v:S)≠0 := by
      intro h
      rw [h,norm_zero] at hv
      exact zero_ne_one hv
    obtain ⟨i,a,ha,hit⟩ := covers (v:S) nv kv
    exact miss (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨⟨a,ha⟩,hit⟩⟩)

#print axioms native_open_kernel_stress_rays

/-- Project away the sphere variable before taking the finite
intersection of open conditions. Every active site keeps its own tags,
and both signs use one positive scale on a given ray. -/
theorem native_signed_ray_collar_of_cover
    {T S N Idx : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [Fintype Idx]
    {Tag : Idx → Type*} (base : Set T) (compact : IsCompact base)
    (row : T → S →L[ℝ] N) (cont : Continuous row)
    (active : Idx → Set T) (closed : ∀ i,IsClosed (active i))
    (tests : ∀ i,Tag i → Bool → Set S) (op : ∀ i j b,IsOpen (tests i j b))
    (hit : ∀ w∈base, ∀ i,w∈active i → ∀ v:S,v≠0 → row w v=0 →
      ∃ (t : Tag i) (a:ℝ),0<a ∧ ∀ b:Bool,a • v∈tests i t b) :
    ∃ pad:Set T, IsCompact pad ∧ base⊆interior pad ∧
      ∀ w∈pad, ∀ i,w∈active i → ∀ v:S,v≠0 → row w v=0 →
        ∃ (t : Tag i) (a:ℝ),0<a ∧ ∀ b:Bool,a • v∈tests i t b := by
  classical
  let rays (i : Idx) := native_open_kernel_stress_rays (N:=N)
    (fun t : Tag i => tests i t false ∩ tests i t true)
    (fun t => (op i t false).inter (op i t true))
  let gate := ⋂ i : Idx,(active i)ᶜ ∪ row ⁻¹' (rays i).choose
  have og : IsOpen gate := isOpen_iInter_of_finite fun i =>
    (closed i).isOpen_compl.union ((rays i).choose_spec.1.preimage cont)
  have follow : base ⊆ gate := by
    intro w hw
    apply mem_iInter.mpr
    intro i
    by_cases live : w∈active i
    · right
      apply ((rays i).choose_spec.2 (row w)).mpr
      intro v nz ker
      obtain ⟨t,a,ha,matchAt⟩ := hit w hw i live v nz ker
      exact ⟨t,a,ha,matchAt false,matchAt true⟩
    · exact Or.inl live
  obtain ⟨pad,cpad,inside,sub⟩ := exists_compact_between compact og follow
  refine ⟨pad,cpad,inside,?_⟩
  intro w hw i hi v nz ker
  rcases mem_iInter.mp (sub hw) i with off|live
  · exact (off hi).elim
  · obtain ⟨t,a,ha,h⟩ := ((rays i).choose_spec.2 (row w)).mp live v nz ker
    refine ⟨t,a,ha,?_⟩
    intro b
    cases b with
    | false => exact h.1
    | true => exact h.2

#print axioms native_signed_ray_collar_of_cover

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
