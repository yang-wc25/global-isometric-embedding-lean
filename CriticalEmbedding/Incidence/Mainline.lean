import CriticalEmbedding.Incidence.ActualMasterRows
import CriticalEmbedding.Incidence.AffineLargeSupportM1
import CriticalEmbedding.Incidence.AlgebraLemmas
import CriticalEmbedding.Incidence.BaselineDetectorElection
import CriticalEmbedding.Incidence.BaselineBlockClassification
import CriticalEmbedding.Incidence.CodeDistance
import CriticalEmbedding.Incidence.CommonCover
import CriticalEmbedding.Incidence.FlaggedStarRewrite
import CriticalEmbedding.Incidence.FundedRegisterRows
import CriticalEmbedding.Incidence.FundedBaselineFaithful
import CriticalEmbedding.Incidence.GoodCopyDerivative
import CriticalEmbedding.Incidence.JointJetFamily
import CriticalEmbedding.Incidence.MeasuringCoupling
import CriticalEmbedding.Incidence.MaterialTableElection
import CriticalEmbedding.Incidence.PairPayment
import CriticalEmbedding.Incidence.PulseReservation
import CriticalEmbedding.Incidence.SiteCost
import CriticalEmbedding.Coefficients.Continuation.FiniteOldPlane
import CriticalEmbedding.Coefficients.Continuation.OldPlaneInventory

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
