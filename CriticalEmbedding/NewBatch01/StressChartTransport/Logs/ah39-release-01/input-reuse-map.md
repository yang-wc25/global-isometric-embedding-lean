# AH39 input reuse and remaining geometric identifications

Read-only phase-one map from the reuse and proof roles. These are candidate input checks, not new B01 claims, additional consumers, or declarations. The existing F04/P04/physical-installation and B08 ownership remains in force. A fresh main and complete claim ledger are required before assigning further work.

## Existing reusable chain

CriticalEmbedding/Foundations/Phase1/StressBundleCore.lean supplies symmetricSquareCore, stressBundleCore_isContMDiff, stressFiberEquiv and stressBundleCore_localTriv_product. It identifies pure stresses with their two tangent-chart slots and supplies the smooth bundle core. For two fixed charts i,k and a smooth material map x:D -> M whose image lies in both base sets on an actual open window O* containing p0, Mathlib/Geometry/Manifold/VectorBundle/Basic.lean supplies the smooth coordChange and ContMDiffOn.coordChangeL. The transition direction, from Mathlib/Topology/VectorBundle/Basic.lean, is T_p = phi_k(x p) o (phi_i(x p))^(-1).

If the caller's actual j_phys satisfies j_phys(p)=T_p o s for one fixed s:S equiv_L Sym^2 V throughout O*, then AH39's J_p=j_phys(p0)^(-1)j_phys(p) equals s^(-1) T_p0^(-1) T_p s. Fixed left/right linear composition and the smooth transition give hJ. If the actual j_phys is constant in these compatible coordinates, J=id and the constant-map smoothness lemma suffices. There is no need to add another generic chart-smoothness producer. The finite-dimensional inner-product assumptions used in the concrete F04 model must not be added to AH39's more general theorem.

## Two concrete candidate checks

1. Identify the actual physical coordinate map on the same marked material window: for every p in O* and q:S, j_phys(p)q = T_p(s q). First check whether the actual tangent and stress charts are induced compatibly, making j constant. Otherwise provide the two fixed chart indices, the same actual material map x, and both image-in-base-set obligations. Equality only at p0 is insufficient. F04/P04 and any B08 independent moving stress-frame retain this geometric responsibility; B08's relative chart must be identified with this same J before reuse.

2. Identify the installed physical row in the same coordinates: for the actual fiber map L_p, source chart tau_p and target chart delta_p, require B(p)(tau_p Q)=delta_p(L_p Q) for every p in O* and actual stress Q. The source chart must be the one used in item 1. CriticalEmbedding/Foundations/Phase1/BundleKernel.lean already supplies bundleRowDomain, bundleRowInChart_apply, bundleRowInChart_contMDiffOn and bundleKernelInChart for a genuine smooth Hom section. If L also depends on independent phase/material parameters, first supply that actual section over the parameter base. Do not replace it with an unrelated smooth family.

These checks do not re-prove the generic row theorem, the central corank or normal-surjectivity assumptions, or the signed election. NativeConsumer requests hJ before choosing H/Psi/z0 and before its later universal quantification over the prescribed metric and material map. A later arbitrary material map in the Gram conclusion cannot discharge the earlier hJ premise.

## Non-solutions and source limits

StressMetric's positive-dual/inverse Hom facts, NativeGram/Tangent's actual cometric coefficients and GramFamily/Smooth's unit-covector normalization have downstream uses, but do not identify an arbitrary moving j_phys. Smoothness of a Gram matrix alone is insufficient: a one-dimensional sign-jumping frame has constant Gram matrix and discontinuous J. This is a counterexample only to that invalid inference, not to the paper's theorem.

The roles read the recovered local StressBundleCore, BundleKernel, StressMetric, NativeGram/Tangent, GramFamily/Smooth and relevant fixed Mathlib sources. INPUT_REUSE.md, StressGeometry.lean and B08's full sources were not re-read in this particular inspection and are not claimed newly covered. The original global Theorem 1 remains open.
