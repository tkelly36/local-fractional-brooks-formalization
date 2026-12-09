# Tablet Index

| Name | Env | Kind | Status | Labels | Title | Imports |
|------|-----|------|--------|--------|-------|---------|
| AdmissibleBrooksDemand | definition | definition | closed | - | Admissibility for the counterexample argument | Demand |
| AvailablePalette | definition | definition | closed | - | Available palette, Section 3.1 | FractionalColoring |
| AvailablePaletteMeasure | lemma | proof | closed | - | Measure of an available palette | AvailablePalette |
| BaseClique | definition | definition | closed | - | Base clique, Section 2 | Preamble |
| BaseCliqueIncidences | lemma | proof | closed | - | Incidences at a base clique | BaseClique, BaseCliqueNeighbors |
| BaseCliqueListDeficit | lemma | proof | closed | - | Large individual lists and a deficient union | BaseCliqueThroughVertex, MeasurableHall |
| BaseCliqueNeighbors | definition | definition | closed | - | Two kinds of outside neighbors, Section 2 | Preamble |
| BaseCliqueOutsidePositive | lemma | proof | closed | - | A base clique has a positive number of nondominating neighbors per vertex | BaseCliqueIncidences, BaseCliqueSize, BaseCliqueThroughVertex, IdentifiedEndpointPalette, MinimumNeighborDegree, SinkCliqueOverlap, SmallLowDegreePalette |
| BaseCliqueOvercoloring | lemma | proof | closed | - | An exact overcoloring of the complement | BaseClique, NoSimplicialVertex, OvercoloringDemand, TrimFractionalColoring |
| BaseCliqueSize | lemma | proof | closed | - | Lower bound on the base-clique size | BaseCliqueThroughVertex, MinimumNeighborCount |
| BaseCliqueStructuralBounds | lemma | proof | open | - | Structural bounds at a base clique | BaseCliqueIncidences, BaseCliqueSize, DangerousCycleClassification, ExtractDangerousCycleBlowup |
| BaseCliqueThroughVertex | lemma | proof | closed | - | Base cliques through minimum-degree vertices | AvailablePaletteMeasure, BaseClique, GlueFractionalColoring, InducedAdmissibleBrooksDemand, MinimumBrooksCounterexample, ThreeVertexListExtension, TrimFractionalColoring |
| ClosedNeighborhoodDemand | lemma | proof | closed | - | Strict closed-neighborhood demand | AvailablePaletteMeasure, GlueFractionalColoring, InducedAdmissibleBrooksDemand, MinimumBrooksCounterexample, TrimFractionalColoring |
| ColoringIndependentBound | lemma | proof | closed | - | Counting independent palettes | FractionalColoring, PaletteCellPartition |
| CycleBlowupInternalNeighbors | lemma | proof | closed | - | Prescribed internal neighbors in a dangerous blowup | DangerousCycleBlowup |
| CycleCommonPalette | lemma | proof | closed | - | Common available color after identifying the endpoints | EssentialCycleBounds, IdentifiedEndpointPalette |
| CycleLowPartCompletion | lemma | proof | closed | - | - | CyclePartTwoList, ReservedVertexExtension |
| CyclePartTwoList | lemma | proof | closed | - | List bound on the low-degree vertices of the third part | AvailablePaletteMeasure, EssentialCycleBounds, NoSimplicialVertex |
| CycleSinkReserveBound | lemma | proof | closed | - | - | CycleBlowupInternalNeighbors, EssentialCycleRestriction, SinkCliqueOverlap |
| DangerousCycleBlowup | definition | definition | closed | - | Dangerous minimum-degree-based five-cycle blowup | Demand |
| DangerousCycleClassification | lemma | proof | closed | - | Classification of dangerous five-cycle blowups | CycleCommonPalette, CycleLowPartCompletion, CyclePartTwoList, CycleSinkReserveBound, FirstCycleEndpointList, ReservedMinimumCliqueExtension, SecondCycleEndpointList, SinkCliqueOverlap, SkewTurtle |
| DegreeTwoInTurtle | lemma | proof | open | - | Every degree-two vertex lies in the low-degree pair of a turtle | BaseCliqueOutsidePositive, DangerousCycleClassification, ExtractDangerousCycleBlowup, GlueColoringsOnClique |
| Demand | definition | definition | closed | - | Demand function, Definition 1.1 | Preamble |
| EssentialCycleBounds | lemma | proof | closed | - | Degree and size bounds for an essential restriction | EssentialCycleRestriction, MinimumNeighborDegree |
| EssentialCycleRestriction | definition | definition | closed | - | Essential restriction of a five-cycle blowup | DangerousCycleBlowup |
| ExactPaletteSubset | lemma | proof | closed | - | Exact measurable selection | Preamble |
| ExistsOptimizedReduction | lemma | proof | closed | - | Attainment of palette optimization | AvailablePaletteMeasure, MeasurableHall, OptimizedReduction, PaletteCellPartition, RealizeReductionMasses, TrimFractionalColoring |
| ExtractDangerousCycleBlowup | lemma | proof | open | - | An overweight new clique forces a dangerous blowup | BaseCliqueIncidences, BaseCliqueThroughVertex, DangerousCycleBlowup, MeasurableHall |
| FinishingInequality | lemma | proof | closed | - | Corrected finishing inequality | Preamble |
| FirstCycleEndpointList | lemma | proof | closed | - | List bound before coloring the first endpoint | AvailablePaletteMeasure, CycleBlowupInternalNeighbors, EssentialCycleBounds, LargeLowDegreePalette, NoSimplicialVertex, SmallLowDegreePalette |
| FractionalColoring | definition | definition | closed | - | Fractional coloring, Definition 1.1 | Preamble |
| GlueColoringsOnClique | lemma | proof | open | - | Gluing exact fractional colorings across a common clique | Demand, FractionalColoring, MeasurableHall, PaletteCellPartition |
| GlueFractionalColoring | lemma | proof | closed | - | Gluing across the available lists | AvailablePalette |
| IdentifiedEndpointPalette | lemma | proof | closed | - | - | AvailablePalette, MinimumBrooksCounterexample, TrimFractionalColoring |
| InducedAdmissibleBrooksDemand | lemma | proof | closed | - | Admissible demands restrict to induced subgraphs | AdmissibleBrooksDemand |
| LargeLowDegreePalette | lemma | proof | closed | - | Large low-degree set, first endpoint | Preamble |
| LocalFractionalBrooks | theorem | proof | closed | - | Local fractional Brooks' theorem | BaseCliqueIncidences, BaseCliqueOutsidePositive, BaseCliqueStructuralBounds, BaseCliqueThroughVertex, Demand, FinishingInequality, FractionalColoring, LostColorAverage, MinimumDegreeThree, SelectMinimumBrooksCounterexample, TightBrooksCounterexample |
| LocalIndependenceBrooks | corollary | proof | closed | - | Local independence Brooks bound | ColoringIndependentBound, Demand, LocalFractionalBrooks |
| LostColorAverage | lemma | proof | closed | - | Corrected strict lost-color average | BaseCliqueIncidences, BaseCliqueOvercoloring, BaseCliqueThroughVertex, ExistsOptimizedReduction, LostMassListBound, LostPalettesDisjoint |
| LostMassListBound | lemma | proof | closed | - | - | BaseCliqueNeighbors, LostPalettesDisjoint |
| LostPaletteSpecial | lemma | proof | closed | - | Lost color is special up to measure zero | OptimizedReduction, SpecialPalette, SwitchablePalettePositive |
| LostPalettesDisjoint | lemma | proof | closed | - | Lost colors intersect only in measure zero | LostPaletteSpecial |
| MeasurableHall | lemma | proof | closed | - | Fractional Hall selection on measurable lists | ExactPaletteSubset, PaletteCellPartition |
| MinimumBrooksCounterexample | definition | definition | closed | - | Minimum counterexample, Section 3.2 | AdmissibleBrooksDemand, FractionalColoring |
| MinimumDegreeThree | lemma | proof | open | - | No degree-two vertices in the minimum counterexample | DegreeTwoInTurtle |
| MinimumNeighborCount | lemma | proof | closed | - | Number of higher-degree neighbors | ClosedNeighborhoodDemand |
| MinimumNeighborDegree | lemma | proof | closed | - | Degree of a neighbor of a minimum-degree vertex | ClosedNeighborhoodDemand, OverweightSetDegreeBound |
| NoSimplicialVertex | lemma | proof | closed | - | No simplicial vertex | ClosedNeighborhoodDemand |
| NonTurtleTiedNeighborCount | lemma | proof | closed | - | - | Turtle |
| OptimizedReduction | definition | definition | closed | - | Optimized reduction, Section 6 | AvailablePalette, Demand |
| OvercoloringDemand | definition | definition | closed | - | Demand for overcoloring, Section 6 | Preamble |
| OverweightSetDegreeBound | lemma | proof | closed | - | Degree bound from an overweight vertex set | AdmissibleBrooksDemand |
| PaletteCell | definition | definition | closed | - | Palette membership cell | Preamble |
| PaletteCellPartition | lemma | proof | closed | - | Finite palette partition | PaletteCell |
| PartTwoStrictDegreeCap | lemma | proof | closed | - | - | DangerousCycleBlowup, MinimumNeighborDegree |
| Preamble | preamble | preamble | closed | - | - | - |
| RealizeReductionMasses | lemma | proof | closed | - | Realization of joint palette-cell masses | Demand, FractionalColoring, MeasurableHall |
| ReservedMinimumCliqueExtension | lemma | proof | closed | - | - | AvailablePaletteMeasure, Demand, GlueFractionalColoring, MeasurableHall |
| ReservedVertexExtension | lemma | proof | closed | - | - | AvailablePaletteMeasure, Demand, ExactPaletteSubset, GlueFractionalColoring |
| SecondCycleEndpointList | lemma | proof | closed | - | List bound at the second endpoint outside the third-part low-degree case | AvailablePaletteMeasure, CycleBlowupInternalNeighbors, EssentialCycleBounds, LargeLowDegreePalette, NoSimplicialVertex, NonTurtleTiedNeighborCount, PartTwoStrictDegreeCap, SmallLowDegreePalette, Turtle |
| SelectMinimumBrooksCounterexample | lemma | proof | closed | - | Minimum-order selection | MinimumBrooksCounterexample |
| SinkCliqueArithmetic | lemma | proof | closed | - | Sink-clique arithmetic, Appendix A | Preamble |
| SinkCliqueListEstimate | lemma | proof | closed | - | List measure at a sink-clique vertex | AvailablePalette |
| SinkCliqueOverlap | lemma | proof | closed | - | Sink-clique overlap obstruction | MeasurableHall, NoSimplicialVertex, SinkCliqueArithmetic, SinkCliqueListEstimate, SinkEndpointExtension |
| SinkEndpointExtension | lemma | proof | closed | - | Extending the two sink-clique endpoints | AvailablePaletteMeasure, Demand, ExactPaletteSubset, GlueFractionalColoring |
| SkewTurtle | definition | definition | closed | - | Skew-turtle | EssentialCycleRestriction |
| SmallLowDegreePalette | lemma | proof | closed | - | Available color with a small low-degree set | Preamble |
| SpecialPalette | definition | definition | closed | - | Special palette, Section 6 | AvailablePalette |
| SwitchablePalette | definition | definition | closed | - | Switchable palette, Section 6 | AvailablePalette |
| SwitchablePalettePositive | lemma | proof | closed | - | Positive switchable measure | BaseCliqueListDeficit, BaseCliqueThroughVertex, MinimumNeighborDegree, SwitchablePalette |
| ThreeVertexListExtension | lemma | proof | closed | - | List extension on a three-vertex path | ExactPaletteSubset, MeasurableHall |
| TightBrooksCounterexample | lemma | proof | closed | - | Tighten a minimum counterexample's demands | NoSimplicialVertex |
| TrimFractionalColoring | lemma | proof | closed | - | Exact demand convention | Demand, ExactPaletteSubset, FractionalColoring |
| Turtle | definition | definition | closed | - | Turtle | EssentialCycleRestriction |

**Total:** 73 nodes | **Closed:** 68 | **Open:** 5
