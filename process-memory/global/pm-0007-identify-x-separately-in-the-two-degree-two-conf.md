---
id: pm-0007-identify-x-separately-in-the-two-degree-two-conf
type: constraint
status: active
coarse_node: global
created: {cycle: 43, request_id: 108}
---

In Section 5's degree-two arguments take the actual Section 4 essential restriction. Write T=V2 union V3 union V4 and n=|T|. In both configurations |X|=2, X consists of the degree-(n-1) vertices of T, and the essential bounds give n<=4 and |V0|+|V2|<=2. Since 1<=|V2|<=|V0|, V2 and V4 are singletons, so |V3|=n-2. For n<=3 both endpoints (degree three or four) miss X, impossible since |V3|<=1. Thus n=4. In a skew-turtle the degree-three endpoints exhaust X, and the two vertices of V3 have at least three prescribed neighbors and, being outside X, degree at least four. In a turtle the degree-four endpoints miss X, so V3=X consists of two degree-three vertices whose prescribed neighbors exhaust their degrees. Nonconsecutive parts are not assumed anticomplete: deduce any required missing edges from the restriction or from these neighborhood counts.
