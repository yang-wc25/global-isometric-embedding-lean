# A nonzero cutoff integral over an interval of centers

Issue #1 comment 7444365588 registers the single spatial Hermitian cutoff integral. The independent file `HermitianCenterIntegralChecks.lean` will query the signature and transitive axioms of `halfHermitianKernel_centerIntegral_cutoff_jet_le`.

Use Lebesgue measure on the real line and centers in [0,1]. Take d=ℓ=R=1, observer x=3, decay degree K=2 and j=J=N=0. Fix a smooth cutoff with inner radius 2 and outer radius 3 about zero. Every selected center’s open plateau ball lies inside its closed inner ball, while the cutoff is zero at the observer. An independent Schwartz slot with inner radius 4 and outer radius 5 attains the same unit complex vector at 3−p for every p in [0,1]. Use that slot for both inputs.

The actual order-zero multilinear integrand then represents the constant −1/2 on the selected interval. This proves its restricted measurability and makes its integral have norm 1/2 because the interval has Lebesgue measure one. Apply the registered theorem with the slot’s two attained seminorm prices, preserving the fixed cutoff, half factor and integrability conclusion. The calculation tests a positive-measure family of centers with an actual nonzero cutoff defect.
