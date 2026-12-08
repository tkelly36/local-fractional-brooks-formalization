---
id: pm-0002-realize-the-optimizing-pattern-masses
type: constraint
status: active
coarse_node: global
created: {cycle: 1, request_id: 1}
---

Section 6 and Appendix B.2 require an attained optimized reduction, not just a feasible thinning or a supremum. Partition by overcolor usage S, use masses for retained patterns R subset S, with fixed row capacities and vertex marginals. Measurable finite splitting realizes every feasible vector inside its own original cells. The finite closed bounded polytope is nonempty; maximize the union-of-lists objective and then the sum-of-lists objective on the maximizing face.
