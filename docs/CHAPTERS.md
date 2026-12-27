# Chapters of the proof

The [statements](../Challenge.lean) and their [proofs](../Solution.lean) have two comparison targets.
The proof uses the definitions in [Statement.lean](../NoAronszajn/Statement.lean). The 80 chapters
below are arranged by subject. The [mathematical account](GUIDE.md) starts with the conclusion and
the preservation argument. Its [dictionary](GUIDE.md#9-dictionary) links individual declarations.

## 1. Tools from forcing

Projections, names, factorization and preservation of branches.

1. [Chain conditions, closure and Easton's lemma](../NoAronszajn/Forcing/ChainConditions.lean)
2. [Systems, trees and their branches](../NoAronszajn/Forcing/SystemsAndTrees.lean)
3. [Names for elements and quotients](../NoAronszajn/Forcing/NamesAndQuotients.lean)
4. [Branch lemmas for quotients](../NoAronszajn/Forcing/BranchLemmas.lean)
5. [The closed rest of an iteration](../NoAronszajn/Forcing/ClosedRest.lean)
6. [Two-step iterations, term forcing and directed closure](../NoAronszajn/Forcing/TwoStepIterations.lean)
7. [Knaster partial orderings and factoring at a cardinal](../NoAronszajn/Forcing/KnasterAndFactoring.lean)
8. [Operations on names for partial orderings](../NoAronszajn/Forcing/OperationsOnNames.lean)
9. [Lower bounds and iterations with full support](../NoAronszajn/Forcing/FullSupportIterations.lean)

## 2. Models of ZFC

The language of membership, the two schemes and passage to a small elementary model.

10. [Formulas](../NoAronszajn/ModelsOfZFC/Formulas.lean)
11. [Countable models and their collapses](../NoAronszajn/ModelsOfZFC/SmallModels.lean)
12. [Elementary set theory in a model of ZFC](../NoAronszajn/ModelsOfZFC/ElementarySetTheory.lean)
13. [The heights of the nodes of a tree](../NoAronszajn/ModelsOfZFC/HeightsOfNodes.lean)

## 3. Boolean-valued models

The construction of a model from the three Boolean requirements.

14. [Collapsing and preserving cardinals, in terms of names](../NoAronszajn/BooleanModels/CollapseAndPreservation.lean)
15. [Extensions which add no new subsets](../NoAronszajn/BooleanModels/NoNewSubsets.lean)
16. [Inverse limits of complete Boolean algebras](../NoAronszajn/BooleanModels/InverseLimits.lean)
17. [Goodness as a Boolean value](../NoAronszajn/BooleanModels/Goodness.lean)
18. [Small names, mixing and the ultrafilter quotient](../NoAronszajn/BooleanModels/TheBooleanUniverse.lean)
19. [The axioms of ZFC](../NoAronszajn/BooleanModels/AxiomsInTheUniverse.lean)
20. [Ordinals and cardinals of the models](../NoAronszajn/BooleanModels/CardinalsInTheUniverse.lean)
21. [Trees in the models](../NoAronszajn/BooleanModels/TreesInTheUniverse.lean)
22. [An ultrafilter giving well-founded membership](../NoAronszajn/BooleanModels/WellFoundedModel.lean)
23. [Three properties of an algebra give the model](../NoAronszajn/BooleanModels/ThreeProperties.lean)

## 4. The large cardinal

The measures for the iteration and the simultaneous matching of the chosen data.

24. [Vopěnka's principle for families of types](../NoAronszajn/LargeCardinals/VopenkaPrinciple.lean)
25. [Measures](../NoAronszajn/LargeCardinals/Measures.lean)
26. [Normal measures on a cardinal](../NoAronszajn/LargeCardinals/NormalMeasures.lean)
27. [Cardinals with Menas functions](../NoAronszajn/LargeCardinals/CardinalsWithMeasures.lean)

## 5. Extensions of a complete Boolean algebra

The behavior of trees in centered extensions and inverse limits.

28. [Centered extensions](../NoAronszajn/BooleanExtensions/CenteredExtensions.lean)
29. [Systems induced by a centering family](../NoAronszajn/BooleanExtensions/SystemsInExtensions.lean)
30. [Coherent choices and good pairs](../NoAronszajn/BooleanExtensions/CoherentChoices.lean)
31. [Inverse systems and the cardinals which they collapse](../NoAronszajn/BooleanExtensions/InverseSystems.lean)
32. [When is an inverse limit good?](../NoAronszajn/BooleanExtensions/GoodLimits.lean)
33. [Good sequences of cardinals](../NoAronszajn/BooleanExtensions/GoodSequences.lean)
34. [Amalgams and absorbing extensions](../NoAronszajn/BooleanExtensions/Amalgams.lean)
35. [The next stage as a product of amalgams](../NoAronszajn/BooleanExtensions/ProductsOfAmalgams.lean)
36. [The construction of an inverse system](../NoAronszajn/BooleanExtensions/ConstructionOfSystems.lean)

## 6. The terminal forcing

The decision of a family of dense sets in one algebra.

37. [Labelled Boolean algebras and extension](../NoAronszajn/TerminalForcing/Conditions.lean)
38. [Candidates for a dense set](../NoAronszajn/TerminalForcing/Candidates.lean)
39. [Deciding fewer than κ dense sets inside one condition](../NoAronszajn/TerminalForcing/DecidingDenseSets.lean)
40. [The successor homomorphism and its normality](../NoAronszajn/TerminalForcing/OneStep.lean)
41. [The action of an embedding](../NoAronszajn/TerminalForcing/ActionOfAnEmbedding.lean)
42. [The hypotheses on a base](../NoAronszajn/TerminalForcing/PlacesForRuns.lean)

## 7. Mitchell-type forcings

The two comparison relations on partial functions with names as values.

43. [Lifting an elementary embedding and the tree property](../NoAronszajn/MitchellForcing/LiftingEmbeddings.lean)
44. [Names for partial orderings and ultrapowers](../NoAronszajn/MitchellForcing/ReflectedPosets.lean)
45. [Lifting through Cohen forcing](../NoAronszajn/MitchellForcing/CohenForcing.lean)
46. [Binary sequences of names](../NoAronszajn/MitchellForcing/BinarySequences.lean)
47. [The Mitchell forcing and its residual](../NoAronszajn/MitchellForcing/TheForcing.lean)
48. [Presenting a name in the ground model](../NoAronszajn/MitchellForcing/PresentationsInTheGroundModel.lean)

## 8. Prepared cardinals

The lottery at a height, the lifting and descent of covers.

49. [Lotteries](../NoAronszajn/PreparedCardinals/Lotteries.lean)
50. [Iterations of uniform forcings](../NoAronszajn/PreparedCardinals/UniformIterations.lean)
51. [The preparation of a cardinal](../NoAronszajn/PreparedCardinals/PreparationOfACardinal.lean)
52. [Lifting an embedding through a preparation](../NoAronszajn/PreparedCardinals/LiftingThroughAPreparation.lean)
53. [Few possible answers](../NoAronszajn/PreparedCardinals/FewAnswers.lean)
54. [Restricting conditions to small sets of coordinates](../NoAronszajn/PreparedCardinals/Restrictions.lean)
55. [A branch lemma for uniform comparison](../NoAronszajn/PreparedCardinals/BranchLemma.lean)
56. [Lifting the embedding and the way back](../NoAronszajn/PreparedCardinals/LiftedEmbedding.lean)
57. [The two principles at a prepared cardinal](../NoAronszajn/PreparedCardinals/PrinciplesAtAPreparedCardinal.lean)

## 9. Successors of singular cardinals

Narrowing a ranked system and recovering a branch after a change of cofinality.

58. [Factorizations and generic ultrafilters](../NoAronszajn/SingularSuccessors/GenericUltrafilters.lean)
59. [Excluding all ranks at one level](../NoAronszajn/SingularSuccessors/ExcludingRanks.lean)
60. [Ranked trees and narrow systems](../NoAronszajn/SingularSuccessors/NarrowSystems.lean)
61. [Cofinal branches at the successor of a singular cardinal](../NoAronszajn/SingularSuccessors/CofinalBranches.lean)
62. [Trees in an inverse limit](../NoAronszajn/SingularSuccessors/TreesInInverseLimits.lean)
63. [A branch lemma for amalgamated products](../NoAronszajn/SingularSuccessors/AmalgamatedBranches.lean)
64. [From uniform to actual comparison](../NoAronszajn/SingularSuccessors/UniformComparison.lean)
65. [The theorem on good singular cardinals](../NoAronszajn/SingularSuccessors/GoodSingularCardinals.lean)

## 10. The global iteration

The choice of the cardinals, the memory of each coordinate and the support of the iteration.

66. [Places and heights](../NoAronszajn/GlobalIteration/PlacesAndHeights.lean)
67. [Rearranging the steps of an iteration](../NoAronszajn/GlobalIteration/RearrangingTheSteps.lean)
68. [The forcing at one index](../NoAronszajn/GlobalIteration/ForcingAtAnIndex.lean)
69. [Factoring the forcing at a prepared cardinal](../NoAronszajn/GlobalIteration/FactoringAtAPlace.lean)
70. [The cardinals of the global iteration](../NoAronszajn/GlobalIteration/Parameters.lean)
71. [The global iteration](../NoAronszajn/GlobalIteration/TheIteration.lean)

## 11. Good cardinals in the iteration

The pairs and singular limits at a fixed index.

72. [The forcing as it is seen from one place](../NoAronszajn/GoodCardinals/SeenFromOnePlace.lean)
73. [Good pairs at an index](../NoAronszajn/GoodCardinals/GoodPairsAtAnIndex.lean)
74. [Harmless forcings](../NoAronszajn/GoodCardinals/HarmlessForcings.lean)
75. [Generic ultrafilters at a prepared cardinal](../NoAronszajn/GoodCardinals/UltrafiltersAtAPreparedCardinal.lean)
76. [Suprema of heights](../NoAronszajn/GoodCardinals/SupremaOfHeights.lean)

## 12. Bridges and the main theorem

The interval between indices, the first condition and the proof of the theorem.

77. [The bridge criterion](../NoAronszajn/Conclusion/BridgeCriterion.lean)
78. [An older index beside a bridge](../NoAronszajn/Conclusion/AnOlderIndex.lean)
79. [The global iteration and its bridges](../NoAronszajn/Conclusion/IterationAndBridges.lean)
80. [The main theorem](../NoAronszajn/Conclusion/MainTheorem.lean)
