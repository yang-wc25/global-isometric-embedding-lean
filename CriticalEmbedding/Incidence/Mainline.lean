module

public import CriticalEmbedding.Incidence.ActualMasterRows
public import CriticalEmbedding.Incidence.AffineLargeSupportM1
public import CriticalEmbedding.Incidence.AlgebraLemmas
public import CriticalEmbedding.Incidence.BaselineDetectorElection
public import CriticalEmbedding.Incidence.BaselineBlockClassification
public import CriticalEmbedding.Incidence.CodeDistance
public import CriticalEmbedding.Incidence.CommonCover
public import CriticalEmbedding.Incidence.FlaggedStarRewrite
public import CriticalEmbedding.Incidence.FundedRegisterRows
public import CriticalEmbedding.Incidence.FundedBaselineFaithful
public import CriticalEmbedding.Incidence.GoodCopyDerivative
public import CriticalEmbedding.Incidence.JointJetFamily
public import CriticalEmbedding.Incidence.MeasuringCoupling
public import CriticalEmbedding.Incidence.MaterialTableElection
public import CriticalEmbedding.Incidence.PairPayment
public import CriticalEmbedding.Incidence.PulseReservation
public import CriticalEmbedding.Incidence.SiteCost
public import CriticalEmbedding.Coefficients.Continuation.FiniteOldPlane
public import CriticalEmbedding.Coefficients.Continuation.OldPlaneInventory

/-!
# Incidence mainline exports

This is the canonical import for the finite plane inventory, the actual old-row
classification, finite flag-star buffers, protected-site cutoffs, funded master
identities, the actual funded-register rank calculation, the common detecting
code from actual baseline relation representatives, actual affine large-support
M1 elections, and the joint finite
jet family. Theorems keep their existing
namespaces so that consumers do not acquire duplicate definitions of a held
row or of the actual measuring solution.

The geometric sparse-rank and short-null exclusions are explicit premises of
the old-row consumer.  Importing this module does not supply those elections
or assert that the complete G01--G05 construction is closed.
-/
