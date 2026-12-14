import CriticalEmbedding.Coefficients.NativePricedFirstTables
import CriticalEmbedding.Coefficients.NativeGaussianMaterialElection
import CriticalEmbedding.Coefficients.NativeReservedHorizontalResponse
import CriticalEmbedding.Coefficients.NativeBufferedGaussianHistory

/-! The separating Whitney immersion, the reserved metric, the horizontal
reference and the embedded initial correction state for one prescribed
metric. The coordinate readout of every initial critical graph is the
same specified height, independently of the horizontal response. -/

noncomputable section
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

open Set Function Filter Manifold Bundle GlobalEmbedding.Paper
open scoped Classical BigOperators ContDiff Topology Bundle Manifold

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open CriticalEmbedding.Reference _root_.CriticalEmbedding.Endpoint Convergence Convergence.Smoothing

attribute [local instance 2100] _root_.CriticalEmbedding.Reference.h1RiemannianTangentNorm

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]

local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Q" => ((n-2)*(n-1)/2)
local notation "Amb" => ReferenceAmbient n

/-- Keep the exact inventory, code, integer, graph prices and pair of
Gaussian parameters of the buffered election. At each unit mark we
restrict its open neighbourhood witness to the point itself. -/
theorem BufferedGaussianMaterialData.original_point_data
    {P : M → Amb} {imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) P x)}
    {g g₀ : Draft.Metric n M} {U : M → Set M} {Nmin : Fin 2 → ℕ}
    {h₇ : 7≤n} {height : M → CriticalEmbedding.E Q} {s : ℝ}
    {dist : M → M → ℝ} {cb db : ℝ} {f : M → Amb}
    (buffered : BufferedGaussianMaterialData P imm g U Nmin g₀ h₇ height s dist cb db f) :
    GaussianGraphMaterialData P imm g U Nmin g₀ h₇ height s dist cb db f := by
  classical
  unfold GaussianGraphMaterialData
  intro hd
  obtain ⟨seed,w,weak,fields,r,hr,pos,«D»,hD,C,minor,support,old,ho,bank,hb,lib,num,t,
    initial,basic,choose⟩ := buffered
  refine ⟨seed,w,weak,fields,r,hr,pos,«D»,hD,C,minor,support,old,ho,bank,hb,lib,num,t,
    initial,basic,?_⟩
  intro region hreg
  obtain ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,margin,sites,copies,χ,reg,inside,nerve,
    code,inCode,detect,select⟩ := choose region hreg
  refine ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,margin,sites,copies,χ,reg,inside,nerve,
    code,inCode,detect,?_⟩
  intro δ hδ J opened mem
  obtain ⟨z,m,atJ,cand,main,mixed,four,buy,prefixBounds⟩ := select δ hδ J opened mem
  refine ⟨z,m,atJ,cand,main,mixed,four,?_,prefixBounds⟩
  intro upper positive
  obtain ⟨ε,hε,sol,geometry,rot,prices⟩ := buy upper positive
  refine ⟨ε,hε,sol,geometry,?_,prices⟩
  obtain ⟨endpoint,V,B,openV,slab,smooth,norm,compare,spray,pick⟩ := rot
  refine ⟨endpoint,V,B,openV,slab,smooth,norm,compare,spray,?_⟩
  intro extra ae W op zero
  obtain ⟨q,hq,p,hp,test,groups,rotation,unit,reads,pair,stable,_,_⟩ := pick extra ae W op zero
  refine ⟨q,hq,p,hp,test,groups,rotation,unit,reads,pair,?_⟩
  intro y hy hit sign hs
  exact OriginalGaussianNeighborhoodAt.to_point
    ((Module.finBasis ℝ (CriticalEmbedding.E n)).reindex (finCongr hd)) (stable y hy hit sign hs)

/-- Price the first two grades of any given physical family directly
from the supplied buffered program. No new material election is used. -/
theorem BufferedGaussianMaterialData.first_table_starts
    {P : M → Amb} {imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) P x)}
    {g g₀ : Draft.Metric n M} {U : M → Set M} {Nmin : Fin 2 → ℕ}
    {h₇ : 7≤n} {height : M → CriticalEmbedding.E Q} {s : ℝ}
    {dist : M → M → ℝ} {cb db : ℝ} {f : M → Amb}
    (buffered : BufferedGaussianMaterialData P imm g U Nmin g₀ h₇ height s dist cb db f)
    (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height) (smooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ P)
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist=(fun x y : M => (riemannianEDist IM x y).toReal)) :
    ∀ {«ι» : Type*} [Fintype «ι»] {atlas : BufferedScalarAtlas «ι» n M} (blocks : PhysicalTransferBlocks atlas),
      FirstTableBlockStarts blocks g h₇ (fun x => s • height x) cb db := by
  have material := BufferedGaussianMaterialData.original_point_data buffered
  intro «ι» inst atlas blocks
  exact GaussianGraphMaterialData.uniform_first_table_starts (g:=g) (g₀:=g₀) (h₇:=h₇)
    (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=f)
    (hh:=hh) (F:=P) (imm:=imm) (regions:=U) (Nmin:=Nmin) smooth material hdist (A:=atlas) blocks

/-- The reference and both approximation estimates are fixed before
the neighbourhood or integer bounds are specified. For each choice of
those bounds the buffered program comes from its responding material. -/
theorem original_metric_uniform_buffered_reference_starts
    (hn : max originalFourThreshold physicalSchurThreshold≤n)
    (g : Draft.Metric n M) :
    let h₇ : 7≤n := (show 7≤6400*(2048+1) by decide).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let dist := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ b₀ : M → CriticalEmbedding.E (2*n+1),
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) ∞ b₀ ∧ Topology.IsEmbedding b₀ ∧
      (∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) b₀ x)) ∧
      let height := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
      ∃ hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height,
        Injective height ∧ (∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E Q) height x)) ∧
      ∃ s : ℝ,0<s ∧ ∃ g₀ : Draft.Metric n M,∃ cb db : ℝ,
        (∀ x v w,g₀.inner x v w=g.inner x v w-s^2*inducedMetric (I:=IM) height x v w) ∧
        (∀ x v,(1/2:ℝ)*g.inner x v v≤g₀.inner x v v) ∧
        Draft.heightMargins (fun x => s • height x) dist cb db ∧
        ‖criticalHeightReadout n h₇‖≤1 ∧
        (∀ u : M → Amb,criticalHeightReadout n h₇ ∘ criticalGraphCoordinates n h₇ ∘
          referenceGraph u height s=(fun x => s • height x)) ∧
        ∀ f : M → Amb,Draft.c1Realizes g₀ f → Draft.approximationContract g₀ f →
          ∃ (refF : M → Amb) (a : ℝ),0<a ∧ a≤1/16 ∧ ContMDiff IM 𝓘(ℝ,Amb) ∞ refF ∧
          ∃ imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) refF x),
            (∀ x,‖refF x-f x‖≤a) ∧ referenceDerivativeBound g₀ f refF a ∧
            ∀ U : M → Set M,(∀ x,U x∈𝓝 x) → ∀ Nmin : Fin 2 → ℕ,
              RespondingMaterialData refF imm g U Nmin g₀ h₇ height s dist cb db f ∧
              BufferedGaussianMaterialData refF imm g U Nmin g₀ h₇ height s dist cb db f := by
  intro h₇
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  let dist := fun x y : M => (riemannianEDist IM x y).toReal
  obtain ⟨b₀,smooth,embed,injb,hh,inject,immersion,s,hs,g₀,cb,db,reserved,half,margins,
    readout,graph,serve⟩ := original_metric_reserved_horizontal_response h₇ g
  let height := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
  refine ⟨b₀,smooth,embed,injb,hh,inject,immersion,s,hs,g₀,cb,db,reserved,half,margins,
    readout,graph,?_⟩
  intro f exactGram approximation
  obtain ⟨refF,a,positive,small,smoothRef,immRef,close,der,response⟩ := serve f exactGram approximation
  refine ⟨refF,a,positive,small,smoothRef,immRef,close,der,?_⟩
  intro U hU Nmin
  have four := exists_four_direction_pulse_fiber (n:=n) (M:=M) ((le_max_left _ _).trans hn)
    refF smoothRef immRef g U hU Nmin
  have material := FourDirectionPulseData.responding_material
    (P:=refF) (imm:=immRef) (U:=U) (Nmin:=Nmin) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
    (cb:=cb) (db:=db) (lim:=f) smoothRef four response
  have buffered := RespondingMaterialData.buffered_gaussian_material
    (f:=refF) (imm:=immRef) (U:=U) (Nmin:=Nmin) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
    (cb:=cb) (db:=db) (lim:=f) ((le_max_right _ _).trans hn) smoothRef material
  exact ⟨material,buffered⟩

/-- The height projection of the actual map in the first correction
block belongs to the same original metric as its measured Gram error.
The entire finite installation can be placed below an arbitrary
absolute radius. -/
theorem original_metric_first_tables
    (hn : max originalFourThreshold physicalSchurThreshold≤n)
    (g : Draft.Metric n M) (U : M → Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2 → ℕ) :
    let h₇ : 7≤n := (show 7≤6400*(2048+1) by decide).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let dist := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ b₀ : M → CriticalEmbedding.E (2*n+1),
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) ∞ b₀ ∧ Topology.IsEmbedding b₀ ∧
      let height := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
      ∃ s : ℝ,0<s ∧ ∃ g₀ : Draft.Metric n M,∃ cb db : ℝ,
        (∀ x v w,g₀.inner x v w=g.inner x v w-s^2*inducedMetric (I:=IM) height x v w) ∧
        (∀ x v,(1/2:ℝ)*g.inner x v v≤g₀.inner x v v) ∧
        Draft.heightMargins (fun x => s • height x) dist cb db ∧
        ∀ f : M → Amb,Draft.c1Realizes g₀ f → Draft.approximationContract g₀ f →
          ∀ {«ι» : Type*} [Fintype «ι»] {atlas : BufferedScalarAtlas «ι» n M} (blocks : PhysicalTransferBlocks atlas),
            FirstTableBlockStarts blocks g h₇ (fun x => s • height x) cb db := by
  intro h₇
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨b₀,hb,embed,_,hh,_,_,s,hs,g₀,cb,db,reserve,half,margin,_,_,choose⟩ :=
    original_metric_uniform_buffered_reference_starts hn g
  refine ⟨b₀,hb,embed,s,hs,g₀,cb,db,reserve,half,margin,?_⟩
  intro f exactGram contract
  obtain ⟨P,a,ha,small,smooth,inj,close,diff,serve⟩ := choose f exactGram contract
  have buffered := (serve U hU Nmin).2
  intro «ι» inst atlas blocks
  exact BufferedGaussianMaterialData.first_table_starts buffered hh smooth rfl blocks

#print axioms BufferedGaussianMaterialData.first_table_starts
#print axioms BufferedGaussianMaterialData.original_point_data
#print axioms original_metric_uniform_buffered_reference_starts
#print axioms original_metric_first_tables

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
