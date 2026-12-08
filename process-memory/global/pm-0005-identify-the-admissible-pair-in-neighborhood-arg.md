---
id: pm-0005-identify-the-admissible-pair-in-neighborhood-arg
type: process-note
status: active
coarse_node: global
created: {cycle: 23, request_id: 64}
---

In Section 3.2, MinimumBrooksCounterexample supplies admissibility of the specific pair (G,f); AdmissibleBrooksDemand specifies what that fact implies. Cite both in a proof block when deriving vertex bounds this way. For a minimum-degree v with r higher-degree neighbors, ClosedNeighborhoodDemand supplies only the strict lower bound 1 < sum on N[v]; the upper bound (delta+1-r)/(delta+1/2)+r/(delta+3/2) uses the admissibility projection, not tight normalization. For a modified graph, original admissibility does not assert admissibility of the new pair: verify its vertex and clique bounds before applying smaller-order minimality.
