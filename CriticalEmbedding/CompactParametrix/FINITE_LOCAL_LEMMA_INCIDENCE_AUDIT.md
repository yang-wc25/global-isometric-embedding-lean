# CP27 independent audit

## Frozen statement and dependencies

At commit `2de2f3e8d384b3edb841d19e9eaebbd993950c5c`, independent GitHub reads returned HTTP 404 for both proposed source paths. The phase record preceded registration in Issue 1 comment `7448371338`. I compared its 56 protected SHA-256 values with the actual bytes. They comprise the previous 54 inputs and the two published CP26 sources. The independent-coordinate argument uses CP25 from commit `840273db0a38a5a8555462d01ed97ef893b70495` and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. [Phase record](FINITE_LOCAL_LEMMA_INCIDENCE_PHASE1.json) · [Plan](FINITE_LOCAL_LEMMA_INCIDENCE_PLAN.md) · [Registration](Logs/finite-local-lemma-incidence-registration.json)

The 774-byte public statement in the first producer matches SHA-256 `b9ba679bdabb84d700d5be5111e59fcc7b2bc47e59d2c6cbf61d4a0b0844b8b7`. It quantifies over a probability measure on an arbitrary measurable space, a jointly independent family of subordinate coordinate σ-algebras, and a finite active event set. Only an active event must be measurable for its specified finite coordinates and satisfy the marginal bound. Each coordinate used by an active event must list that event in a menu of cardinality at most `c + 1`. The ambient event and coordinate types can be infinite. The returned lower bound uses the supplied law, finite family and natural number `k * c`. [Producer](FiniteLocalLemmaIncidence.lean)

## Counting and joint independence

Fix an active event $i$. For each coordinate in its support $L_i$, removing $i$ from the incidence menu drops its cardinality by exactly one. The union of the reduced menus therefore has size at most $|L_i|c\le kc$, even if two menus repeat another event or contain inactive labels. This union supplies CP25's finite neighbor set. For any allowed nonneighbor block $T$, put $U=\bigcup_{j\in T}L_j$. A shared coordinate in $L_i\cap U$ would give an active $j\in T$ in the menu for that coordinate. Since $i\notin T$, the reduced menu still contains $j$, contradicting disjointness of $T$ from the neighbor set.

Each complement in the joint avoidance event for $T$ is measurable for the joined σ-algebra of $U$, hence so is their finite intersection. Mathlib's `indep_iSup_of_disjoint`, `Indep.indepSet_of_measurableSet` and `IndepSet.measure_inter_eq_mul` successively give independence of the two joined σ-algebras, independence of the two selected events and the exact product identity. Taking `ENNReal.toReal` supplies CP25's real-valued hypothesis for every $T$ in the **same** measure. This proof allows dependence among the members of $T$. When $k=0$, all active supports are empty. When $c=0$, an active event exhausts each menu it uses. Both cases give empty neighbor sets. With an empty active family even a negative marginal parameter is admissible when it satisfies the numerical cutoff. [CP25](FiniteLocalLemmaExp.lean)

## Three consumer examples

The reader builds two independent, uniform eight-sided coordinates using `Measure.pi`, their evaluation maps and `iIndepFun_pi`. I separately enumerated all 64 points and all eight admissible pairs of an active event and a nonneighbor subset in the full three-event example.

| Consumer | Independent calculation |
| --- | --- |
| All three events | The first event reads the first coordinate. The last two are equal and read the second. Each has probability $1/8$. The last two intersect with probability $1/8$, and their marginal product is $1/64$. The joint avoidance set has $7\cdot7=49$ points, giving $49/64$. CP27 supplies the lower bound $e^{-3/2}$. |
| Extra inactive label | Only label zero is active. Its menu contains zero and the inactive label one. With $k=c=1$ the reader obtains the lower bound $e^{-1/2}$. |
| Empty active set | The empty supports and menus, $k=c=0$, and $p=-1$ give a lower bound of one for the whole board. |

All three anonymous examples call the public theorem. The corrected reader has four private abbreviations, five private definitions, seven private lemmas and one public-name axiom query. [Consumer plan](FINITE_LOCAL_LEMMA_INCIDENCE_CONSUMER_PLAN.md) · [Consumer](FiniteLocalLemmaIncidenceChecks.lean)

## Manuscript boundary

In the pinned manuscript, lines 2910–2927 use bounds on raw variables per event, counts of events sharing a variable and probabilities in the actual sampling law. CP27 takes the supporting coordinates, menus and marginal bounds as data. Original Correction Q02.05 retains the geometric support and incidence counts, the measurable countable Diophantine event on one coordinate, and the successful common tuple for both widths before the later fit. The global embedding theorem remains open.

## Application at one scale

A direct call to CP25 with graph degree $D$ needs $ep(D+1)<1$. The incidence count can be larger because one other event may share several coordinates. I enumerated the application note's four independent uniform residues modulo eight. The sum vanishes on 512 of 4,096 tuples. With two indexed copies of this event, each of the four canonical menus contains both labels, the graph degree is one, and the incidence bound is four. Thus $e/4<1<5e/8$ and actual avoidance is $7/8$. For an actual shared-coordinate graph-degree bound $B(h)\ge0$, the canonical menus allow $c=\lceil B(h)\rceil$. With $k\le4$, $kc+1\le5(B(h)+1)$. Consequently $p(h)(B(h)+1)\to0$ pays for that conservative degree bound at sufficiently small scales. This argument applies to the canonical menus. A caller who adds potential neighbors must also bound the enlarged menus. [Application note](FINITE_LOCAL_LEMMA_INCIDENCE_APPLICATION.md)

## Prepublication verification

The producer stayed at 3,132 bytes, SHA-256 `a00e1af32d6db64537a6f88b60d7e8f2a90a212f44c89b656350a0870ce9d00c`. The first compiled reader was 5,249 bytes, SHA-256 `290c4d07284ce22455d62e21c14058f056931833922e71fc4115e9e0a4eb45f9`. The corrected reader is 5,442 bytes, SHA-256 `49473647f7569f681ae90e6d60e4671e1f952c03c58b87711ce9e8094aa014f1`. The correction made the private coordinate σ-algebra an abbreviation, specified the ambient measurable space and the indexed family for a supremum, and computed the constant two-factor product as a square. The 1,851 bytes covering all three anonymous examples, their proofs and both queries are identical, SHA-256 `9ec8fe16aa5b99b178db44a6aa00873d94f3f925b996c81910c808e4d787084c`.

I checked all 28 archived source, runner, query, output and receipt files against the machine verification, SHA-256 `213b69f8a564e48c6f4f004115c8901a89c657f3dc0505af3607da7f247cd858`. Every byte count, SHA-256 and Git blob ID agreed. [Verification](FINITE_LOCAL_LEMMA_INCIDENCE_VERIFICATION.json) The frozen inputs matched both sides of every run.

| Attempt | Actual command | Inputs | Outcome |
| --- | --- | ---: | --- |
| 01 | Strict producer | 71 | Exit 0 in 2.435374487 s, zero warnings, empty output. The producer contains no axiom query. |
| 02 | First joint Lake build | 82 | Exit 1 in 10.032897761 s. Lake built the producer. The initial reader failed at the ambient type, supremum inference and finite product, leaving its product goal open. The output preserves four reader warnings, including three from error recovery, seven existing compatibility warnings and the downstream import diagnostics. |
| 03 | Fresh strict type and axiom query | 71 | Exit 0 in 1.469076870 s, zero warnings, one standard axiom report. |
| 04 | Corrected strict reader | 82 | Exit 0 in 1.974544487 s, zero warnings, one standard axiom report. |
| 05 | Final joint Lake build with project root | 82 | Exit 0 in 7.455670373 s across 2,745 jobs. Lake built the corrected reader and printed one standard axiom report. Its seven compatibility warnings come from GlobalEmbedding's induced metric (five) and the existing target module (two). |

The producer object at attempt 02 has SHA-256 `60ceac0fe8a5e25f1e61422116dbe283670ad78e8e8fc2c15bdb2d46b86048d4`, also recorded in attempts 03–05. The final reader object's hash is `26d108c999915d6f98cfd4dd0378d32e1374caee81e694b2f02ae63a10ce2c64`. The accepted reports in attempts 03, 04 and 05 list precisely `propext`, `Classical.choice` and `Quot.sound`. The same list also appeared in the failed first Lake build. The fresh query prints the three universe parameters, outer binders and explicit premises. The default printer hides the measurable-space argument in its rendering of `MeasurableSet (A i)`. The 774-byte source header and the compiled use of `hA` identify that argument as the join over $L_i$. [Initial Lake output](Logs/FiniteLocalLemmaIncidence/attempt02/lean.log) · [Fresh query](Logs/FiniteLocalLemmaIncidence/attempt03/lean.log) · [Final Lake output](Logs/FiniteLocalLemmaIncidence/attempt05/lean.log)

This is CP27's prepublication audit. A source publication, immutable readback and rebuild of the downloaded pair are separate milestones. At this checkpoint the public total remains 74 declarations across 42 source, check and observer files.

## Incorporated CP26 postpublication evidence

I separately checked the 22 artifacts in CP26's postpublication verification against commit `d52b9da6b0cb18e1cc7b33037e49c04adf385997` and its 70-file immutable readback. The initial reset helper expected 32 generated paths, exited 1 and deleted zero. The caller nevertheless started attempt 06, which exited 0 using cached outputs. After the exact two-module inventory was established, the reset removed 16 producer artifacts and eight ordinary-reader artifacts. Attempt 07 then actually built both downloaded sources, completing 3,030 jobs in 19.645080307 s with exit 0 and 15 compatibility warnings. Attempt 08 used those objects for the fresh strict query, exited 0 in 2.733482441 s with zero warnings and reported the three standard axioms. Attempts 07 and 08 satisfy the two postpublication checks. [CP26 readback](READBACK_POSITIVE_MEAN_FINITE_SUPPORT.json) · [CP26 postpublication verification](POSITIVE_MEAN_FINITE_SUPPORT_POST_PUBLICATION_VERIFICATION.json)
