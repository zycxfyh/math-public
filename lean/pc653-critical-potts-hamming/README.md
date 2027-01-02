# Critical Potts one-step Hamming obstruction

[Physics Commons (OpenRSI-Physics), problem PC-653](https://openrsi.foundation/openrsi-physics/commons/p/PC-000653/); prior context: [Gheissari and Lubetzky](https://arxiv.org/abs/1607.02182v3), Dobrushin and path coupling. No problem prose, official checker, or other source code copied.

For finite uniform-site critical four-state Potts one-step dynamics on an n by n torus (n>=3), there is an initial pair at Hamming distance one for which every nonnegative real output coupling with the specified marginal laws has expected Hamming cost at least 1+23/(40*n^2), in particular 383/360 at n=3. The exact local rational TV maximum is 63/160. The proof uses a finite color-count observable, not restriction to equal update sites. No W1 equality, minimizing coupling, continuous-time semigroup, mixing rate, full PC-653 resolution.

[Native terminal](PC653TorusMoment.lean) · [Local arithmetic](PC653LocalExact.lean) · [Fresh consumer](PC653Fresh.lean) · [Native qualification](PC653-PUBLIC-VERIFICATION.json). Five accepted modules and 25 explicit audited declarations, 35 reports, standard three or subsets, zero sorry. The negative source is retained as text only, excluded from accepted builds. Actual original qualification on Lean 4.38.0-rc2 and Mathlib b7808c32e98265187e4a9da8ff7380cebbf94efc; public-clean replay is a separate status.
