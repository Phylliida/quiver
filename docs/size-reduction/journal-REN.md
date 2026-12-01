## 2026-12-01T02:40:46-08:00 REN port start
- Read brief, REN.md, KLR a2. Inspecting source layout, our toolchain/Mathlib, computing dependency cone.
- Cone: 578 modules (577 + SmallPresentation.lean), 89,496 lines. Higman cone (Theorem + deps): 106 modules, 23,222 lines. Only `public import` (no meta import); 568 files `@[expose] public section`, 10 `public section`. No sorry/admit/axiom/native_decide in cone.
- Missing Mathlib modules in our pin: Basic.Finite.{Prod,Sum} -> Data.Finite.{Prod,Sum}; Order.Int.ConditionallyCompleteOrder -> Data.Int.ConditionallyCompleteOrder; Algebra.Group.Pi.Torsion -> (check, IsMulTorsionFree is in Algebra.Group.Pi.Lemmas?). IsMulTorsionFree exists in our Mathlib.
- Our Mathlib uses `module` syntax, so toolchain accepts it: KEEP module/public import/@[expose] public section (only import paths renamed).
- NAMESPACE COLLISION with KLR: Monoid.CoprodI.{lift_injective_of_neWord_nontrivial,NeWord.*,of_int_eq_zpow}, FreeGroup.unitGenerator_zpow_ne_one (AdianRabin/GroupTheory/CoprodILemmas.lean) and Monoid.CoprodI.* in UniversalGroup/Foundations/Coproduct.lean. => wrap every ported file in outer `namespace Ren` (after the public-section line; `end Ren` at EOF). Main names become Ren.UniversalGroup.higman_embedding, Ren.SmallPresentationStatements.* .
- Dependency-ordered module list (leaves first; prefix SmallPresentation. omitted; [H] = Higman cone):
  1. Basic
  2. UniversalGroup.Foundations.Presentation [H]
  3. Seed.Interface
  4. Words
  5. PackingWords
  6. Computability
  7. NormalGeneration
  8. PackingConsequences
  9. UniversalGroup.Host.Words [H]
  10. UniversalGroup.Foundations.Conjugation
  11. UniversalGroup.Embedding.CompressionIdentities
  12. UniversalGroup.Embedding.Presentations
  13. Seed.Abelianization
  14. UniversalGroup.Foundations.Coproduct [H]
  15. UniversalGroup.Simulator.Core.PowerHNNModel [H]
  16. UniversalGroup.Foundations.HNN.NormalForms [H]
  17. UniversalGroup.Coding.Data [H]
  18. UniversalGroup.Simulator.Core.SupportedRules [H]
  19. UniversalGroup.Simulator.Core.CStage [H]
  20. UniversalGroup.Simulator.Core.PinchClassification [H]
  21. UniversalGroup.Simulator.Core.RecognitionContexts [H]
  22. UniversalGroup.Simulator.Core.ContextNormalForm [H]
  23. UniversalGroup.Simulator.Core.Lemma4Pinch [H]
  24. UniversalGroup.Foundations.HNN.Multiple [H]
  25. UniversalGroup.Foundations.HNN.Multiple.Flat [H]
  26. UniversalGroup.Foundations.HNN.Multiple.FlatUniqueness [H]
  27. UniversalGroup.Simulator.Core.IntersectionData [H]
  28. UniversalGroup.Simulator.Core.BaseHNN [H]
  29. UniversalGroup.Simulator.Core.CoreLift [H]
  30. UniversalGroup.Simulator.Core.PinchCoefficientClassification [H]
  31. UniversalGroup.Simulator.Core.CoefficientShapes [H]
  32. UniversalGroup.Simulator.Core.BoundaryPinch [H]
  33. UniversalGroup.Simulator.Core.BaseNormalForm [H]
  34. UniversalGroup.Simulator.Core.FreeBasis [H]
  35. UniversalGroup.Simulator.Core.BaseIntersections [H]
  36. UniversalGroup.Simulator.Core.IntersectionsTransport [H]
  37. UniversalGroup.Simulator.Core.CoefficientSigns [H]
  38. UniversalGroup.Simulator.Core.Mod5.Quotient [H]
  39. UniversalGroup.Simulator.Core.Mod5.BaseWords [H]
  40. UniversalGroup.Simulator.Core.Mod5.WordLength [H]
  41. UniversalGroup.Simulator.Core.Mod5.Sparsity [H]
  42. UniversalGroup.Simulator.Core.PositiveWords [H]
  43. UniversalGroup.Simulator.Recognition.Core [H]
  44. UniversalGroup.Computability.Machine.PartialRecursiveMachine [H]
  45. AdianRabin.Presentation
  46. AdianRabin.Computability
  47. AdianRabin.Machine.FixedTuringMachine
  48. UniversalGroup.Computability.Machine.TM1BinaryAdapter [H]
  49. UniversalGroup.Coding.Thue.Core [H]
  50. UniversalGroup.Computability.Machine.ThueBridge [H]
  51. UniversalGroup.Computability.Machine.PostMachineThue [H]
  52. UniversalGroup.Computability.Machine.TM0PostAdapter [H]
  53. UniversalGroup.Computability.Machine.SupportedTM1Thue [H]
  54. AdianRabin.Machine.TM1BinaryAdapter
  55. AdianRabin.Machine.SupportedTM1Thue
  56. AdianRabin.Thue.Core
  57. AdianRabin.Thue.Matiyasevich.Reduction
  58. AdianRabin.Thue.FiniteReindex
  59. AdianRabin.Thue.FixedSeed
  60. UniversalGroup.Coding.Thue.FinalStage [H]
  61. UniversalGroup.Coding.Thue.PriorityStage [H]
  62. UniversalGroup.Coding.Thue.RowSelection [H]
  63. UniversalGroup.Coding.Thue.ContextualSelection [H]
  64. UniversalGroup.Coding.Thue.PriorityReflection [H]
  65. UniversalGroup.Coding.Thue.PriorityForward [H]
  66. AdianRabin.Thue.Matiyasevich.FinalStage
  67. AdianRabin.Thue.Matiyasevich.PriorityStage
  68. UniversalGroup.Coding.Thue.BinaryStage [H]
  69. AdianRabin.Thue.Matiyasevich.Padding
  70. AdianRabin.Thue.Matiyasevich.BinaryStage
  71. AdianRabin.Thue.Matiyasevich.Compression
  72. AdianRabin.Thue.Matiyasevich.RowSelection
  73. AdianRabin.Thue.Matiyasevich.PriorityForward
  74. AdianRabin.Thue.Matiyasevich.ContextualSelection
  75. AdianRabin.Thue.Matiyasevich.PriorityReflection
  76. AdianRabin.Thue.StandingDatum
  77. UniversalGroup.Simulator.Data [H]
  78. UniversalGroup.Host.PositiveEvaluation [H]
  79. UniversalGroup.Simulator.Codes.Free [H]
  80. UniversalGroup.Simulator.Relations [H]
  81. UniversalGroup.Simulator.Model [H]
  82. UniversalGroup.Simulator.Core.FreeSubgroups [H]
  83. UniversalGroup.Foundations.HNN.AdjoinFree [H]
  84. UniversalGroup.Simulator.FreeLetters [H]
  85. UniversalGroup.Simulator.Codes.Bases [H]
  86. UniversalGroup.Host.EllAlgebra [H]
  87. UniversalGroup.Simulator.Recognition.Algebra [H]
  88. UniversalGroup.Simulator.Recognition.Forward [H]
  89. AdianRabin.Borisov.Construction
  90. AdianRabin.GroupTheory.HNNLemmas
  91. AdianRabin.Borisov.Model.ConverseCore
  92. AdianRabin.Borisov.Model.FinalModel
  93. AdianRabin.Borisov.Criterion
  94. UndecidableSeed
  95. GordonWords
  96. Gordon
  97. UniversalGroup.Higman.Enumeration [H]
  98. UniversalGroup.Computability.Enumerable [H]
  99. UniversalGroup.Computability.Words [H]
  100. UniversalGroup.Computability.WordProblem [H]
  101. UniversalGroup.Computability.Generators [H]
  102. AdianRabin.Gordon.Construction
  103. AdianRabin.Gordon.Amalgam
  104. AdianRabin.GroupTheory.CoprodILemmas
  105. AdianRabin.MillerTancer.LeftNormalForm
  106. AdianRabin.Gordon.LeftNormalForm
  107. AdianRabin.Gordon.RightNormalForm
  108. AdianRabin.Gordon.Embedding
  109. GordonInjection
  110. AmalgamNormalForm
  111. ExternalAmalgam
  112. GordonTorsion
  113. HostPartition
  114. HNNTorsion
  115. UniversalGroup.Foundations.HNN.Identifying [H]
  116. HostBaumslagSolitar
  117. HostModel
  118. SignedCoding
  119. PackingBase
  120. Elimination
  121. PackingAlgebra
  122. PackingKernel
  123. StructuralDefinitions
  124. CentralDefects
  125. CentralLifting
  126. Extensions
  127. KernelSandwich
  128. PackingReduction
  129. Arithmetic
  130. HostAlgebra
  131. HostArithmetic
  132. AbsorbedPacking
  133. HostAffine
  134. SlotIsolation
  135. PackingBaseProduct
  136. HostFiber
  137. AbsorbedKernel
  138. ConversionWords
  139. PermutationCycles
  140. PermutationCyclePartition
  141. PermutationCycleCounts
  142. PermutationCycleIntervalSplit
  143. PermutationCycleCut
  144. SmallCancellationGeometryCounts
  145. SmallCancellationGeometryRibbon
  146. SmallCancellationGeometryRibbonCounts
  147. SmallCancellationGeometryComponents
  148. SmallCancellationGeometryCorridorCycleCuts
  149. SmallCancellationGeometryVertexCut
  150. SmallCancellationGeometryCorridorComponents
  151. SmallCancellationGeometryEulerSpaces
  152. SmallCancellationGeometryEulerGradients
  153. SmallCancellationGeometryEuler
  154. SmallCancellationGeometryCorridorCuts
  155. SmallCancellationGeometryCorridorRefinement
  156. SmallCancellationGeometryCorridorNested
  157. RelationExtension
  158. RelationCoordinates
  159. IdentitySequences
  160. WeightedIdentitySequences
  161. PeifferIdentities
  162. SmallCancellationGeometryPairing
  163. SmallCancellationGeometryPairingRibbon
  164. SmallCancellationGeometryIdentityBoundary
  165. SmallCancellationGeometryIdentityCorridors
  166. SmallCancellationGeometryIdentityDarts
  167. SmallCancellationGeometryCorridorBlock
  168. SmallCancellationGeometryIdentityBands
  169. SmallCancellationGeometryIdentityRibbon
  170. SmallCancellationGeometryCorridorRotation
  171. SmallCancellationGeometryCorridorRelabel
  172. SmallCancellationGeometryPairingFaces
  173. SmallCancellationGeometryPairingFacesCounts
  174. SmallCancellationGeometryCorridorPlanarity
  175. PermutationCycleDeletion
  176. SmallCancellationGeometryCorridorEndpoints
  177. SmallCancellationGeometryEulerDual
  178. SmallCancellationGeometryBigon
  179. SmallCancellationGeometryBigonFaces
  180. PermutationCycleRemoval
  181. SmallCancellationGeometryBigonCounts
  182. SmallCancellationGeometryBigonWords
  183. SmallCancellationGeometryBigonBlocks
  184. SmallCancellationGeometryBigonConnectivity
  185. SmallCancellationGeometryBigonLabels
  186. SmallCancellationGeometryCorridorSuppression
  187. SmallCancellationGeometryCorridorEndpointsSuppression
  188. SmallCancellationGeometryCorridorEndpointsRibbon
  189. SmallCancellationGeometryEulerRestriction
  190. SmallCancellationGeometryCorridorEndpointsRestriction
  191. SmallCancellationGeometryCorridorEndpointsEuler
  192. SmallCancellationGeometryEulerComponent
  193. SmallCancellationGeometryIdentityVertices
  194. SmallCancellationGeometryIdentityPlanarity
  195. SmallCancellationGeometryAugmentedRibbon
  196. SmallCancellationGeometryRelativeFaces
  197. SmallCancellationGeometryReduction
  198. SmallCancellationGeometryAugmentedLabels
  199. FreeGroupCentralizer
  200. FreeGroupCentralizerRoots
  201. FreeGroupCentralizerWords
  202. RelationDerivative
  203. RelationDerivativeExact
  204. RelationDerivativeEquivariance
  205. RelationDerivativeNaturality
  206. RelationDerivativeDirectSum
  207. RelationDerivativeCosets
  208. RelationAbelianization
  209. WeightedRelationBasis
  210. RelativeWeightedSplitting
  211. RelationDerivativeSplitting
  212. WeightedEquivariance
  213. RelationDerivativeDetector
  214. UniversalCentralExtension
  215. Homology
  216. HopfNaturality
  217. HopfExact
  218. RelativeHopfDetector
  219. KunnethSplitting
  220. FreeProductHomology
  221. FreeProductPresentation
  222. RelationDerivativeSchur
  223. QuotientRelatorLifts
  224. RelationDerivativeQuotient
  225. SmallCancellationData
  226. RelationDerivativeRows
  227. SmallCancellationRoots
  228. SmallCancellationGeometrySprayBoundary
  229. SmallCancellationGeometryCanonicalWords
  230. SmallCancellationDipoleCoordinates
  231. SmallCancellationGeometrySprayPotentials
  232. SmallCancellationGeometryIdentityBasedPaths
  233. SmallCancellationGeometrySprayCorridors
  234. SmallCancellationGeometrySprayEdgeWeights
  235. BasedIdentityReduction
  236. SmallCancellationDipoleWeights
  237. SmallCancellationDipoleRibbon
  238. SmallCancellationGeometryCornerPotentials
  239. SmallCancellationGeometryCornerCancellation
  240. SmallCancellationGeometryRelativeCornerWords
  241. SmallCancellationGeometryRelativeCornerLabels
  242. SmallCancellationGeometryCornerPotentialCancellation
  243. PermutationCycleProducts
  244. SmallCancellationGeometryBoundaryProducts
  245. SmallCancellationGeometryCorridorMergeCycles
  246. SmallCancellationGeometryCorridorEndpointsFaces
  247. SmallCancellationGeometryCornerCancellationFaces
  248. SmallCancellationGeometryCornerCancellationCounts
  249. SmallCancellationGeometryCornerCancellationCycles
  250. SmallCancellationGeometryCornerCancellationComponents
  251. SmallCancellationGeometryCornerCancellationRegions
  252. SmallCancellationGeometryMarkedFactor
  253. SmallCancellationGeometryFactorDisc
  254. SmallCancellationGeometryAugmentedFactor
  255. PermutationCycleProductsFin
  256. SmallCancellationGeometryIdentityVertexWords
  257. SmallCancellationGeometryCanonicalFactor
  258. SmallCancellationDipoleSplice
  259. SmallCancellationDipolePairRefinement
  260. SmallCancellationDipoleAugmentedOrigins
  261. SmallCancellationGeometryRelativeBlocks
  262. SmallCancellationGeometryBigonDetection
  263. SmallCancellationGeometryRelativeBlockRibbon
  264. SmallCancellationGeometryRelativeTagged
  265. SmallCancellationAugmentation
  266. SmallCancellationAugmentationQuotient
  267. SmallCancellationAugmentationWords
  268. SmallCancellationGeometryRelativeBands
  269. SmallCancellationGeometryRelativeOriginalBands
  270. SmallCancellationBandPieces
  271. SmallCancellationGeometryRelativeMetric
  272. SmallCancellationDipoleAugmentedRotation
  273. SmallCancellationDipoleAugmentedReadings
  274. SmallCancellationGeometryVertexTransport
  275. SmallCancellationGeometryAugmentedLocal
  276. SmallCancellationGeometryRelativeCornerProducts
  277. SmallCancellationGeometryRelativeCornerFaces
  278. SmallCancellationGeometryRelativeCornerUnchanged
  279. SmallCancellationGeometryRelativeRestriction
  280. SmallCancellationGeometryRelativeExtractionData
  281. SmallCancellationGeometryRadial
  282. SmallCancellationGeometryEdgeContraction
  283. SmallCancellationGeometryEdgeContractionTopology
  284. SmallCancellationGeometryBoundaryOneVertex
  285. SmallCancellationGeometryBoundaryTheorem
  286. SmallCancellationGeometryRadialBoundary
  287. SmallCancellationGeometryRelativeExtractionSystem
  288. SmallCancellationGeometryRelativeExtractionReadings
  289. SmallCancellationGeometryCanonicalReadings
  290. SmallCancellationGeometryMarkedNormalization
  291. SmallCancellationGeometryMarkedRealization
  292. SmallCancellationGeometryMarkedBoundary
  293. SmallCancellationGeometryMarkedBands
  294. SmallCancellationGeometryRelativeReduction
  295. SmallCancellationGeometryMarkedBigon
  296. SmallCancellationGeometryMarkedReduction
  297. SmallCancellationGeometryMarkedReadings
  298. SmallCancellationGeometryRelativeReadingReduction
  299. SmallCancellationGeometryMarkedCurvature
  300. SmallCancellationDipoleRelativeWeights
  301. SmallCancellationDipoleRelativeFactorFaces
  302. SmallCancellationGeometryMarkedPicture
  303. SmallCancellationGeometryMarkedPictureRealization
  304. SmallCancellationGeometryMarkedMinimality
  305. SmallCancellationGeometryMarkedPictureCounts
  306. SmallCancellationGeometryMarkedPictureRestriction
  307. SmallCancellationGeometryFactorCornerCancellation
  308. SmallCancellationGeometryMarkedOldCancellation
  309. SmallCancellationGeometryFaceCap
  310. SmallCancellationGeometryFaceCapProducts
  311. SmallCancellationGeometryFaceCapTopology
  312. SmallCancellationGeometryFaceCapLabels
  313. SmallCancellationDipoleRelativeFactorRotation
  314. SmallCancellationGeometryFaceCapPicture
  315. SmallCancellationGeometryRelativeExtractionRegions
  316. SmallCancellationGeometryRelativeExtractionStep
  317. SmallCancellationGeometryCornerCancellationValidFaces
  318. SmallCancellationGeometryMarkedOldCap
  319. SmallCancellationGeometryMarkedNoOld
  320. SmallCancellationDipoleRelativeRetainedWords
  321. SmallCancellationGeometryMarkedReplacement
  322. SmallCancellationGeometryPositiveRefinement
  323. SmallCancellationDipoleDeletion
  324. SmallCancellationDipolePlanarBands
  325. SmallCancellationDipolePlanarity
  326. SmallCancellationDipoleTopology
  327. SmallCancellationDipoleRelativePotentials
  328. SmallCancellationDipoleRelativeDeletion
  329. SmallCancellationDipoleAugmentedCoordinates
  330. SmallCancellationDipolePairOrbits
  331. SmallCancellationAugmentedWordInjectivity
  332. SmallCancellationGeometryMatchedVertices
  333. SmallCancellationDipolePairMatchedCoordinates
  334. SmallCancellationDipolePairFactorDiscs
  335. SmallCancellationDipoleRelativeSplice
  336. SmallCancellationDipolePairFactorReadings
  337. SmallCancellationGeometryFactorReclassification
  338. SmallCancellationGeometryEmbeddedRefinement
  339. SmallCancellationDipoleRelativeFactorSplice
  340. SmallCancellationDipolePairFactorReplacement
  341. SmallCancellationDipolePairMatchedReplacement
  342. SmallCancellationFactorEmbedding
  343. RelativeIdentityDescent
  344. WeightedNaturality
  345. RelativeRelationDescent
  346. RelationIdentityRows
  347. SmallCancellationGeometryOldErasure
  348. SmallCancellationDipoleBookkeeping
  349. SmallCancellationDipoleIdentityRibbon
  350. SmallCancellationGeometryIdentityCornerPotential
  351. SmallCancellationGeometryCanonicalNewDarts
  352. SmallCancellationGeometryRibbonTransport
  353. SmallCancellationGeometryCanonicalErasure
  354. SmallCancellationGeometryCanonicalWeights
  355. SmallCancellationGeometryRelativeCurvature
  356. SmallCancellationDipoleAugmentedMetric
  357. SmallCancellationDipoleRelativeExistence
  358. SmallCancellationDipoleAugmentedTransport
  359. SmallCancellationDipoleAugmentedPair
  360. SmallCancellationDipoleAugmentedDeletion
  361. SmallCancellationDipoleRelativeBalance
  362. SmallCancellationCanonicalBalance
  363. SmallCancellationIdentityReduction
  364. RelationDerivativeCosetAction
  365. CyclicModuleObstruction
  366. CyclicModuleRegular
  367. CyclicModuleDirectSum
  368. CyclicModuleFiniteOrder
  369. CyclicModuleRotation
  370. RelationDerivativeCyclicCoordinates
  371. RelationDerivativeCyclicOld
  372. CyclicModulePermutation
  373. CyclicModuleCosets
  374. CyclicModuleGroupOrbit
  375. CyclicModuleAdaptedCosets
  376. RelationDerivativeCyclicOldTorsion
  377. CyclicModuleExactSequence
  378. CyclicModulePresentation
  379. CyclicModuleRelationTransport
  380. RelationPeriodic
  381. RelativeCyclicTorsion
  382. RelationTorsionRows
  383. RelativeSmallCancellation
  384. PerfectificationData
  385. PositiveMarkerOverlap
  386. PerfectificationOverlap
  387. ConversionPerfect
  388. ConversionCentral
  389. ConversionIdentification
  390. ConversionRelationExtension
  391. ConversionClosed
  392. MitosisWords
  393. MitosisModel
  394. MitosisLifting
  395. DetectorWords
  396. FiberProduct
  397. DetectorModel
  398. DetectorAbelianization
  399. Families
  400. Noncyclic
  401. ConversionPipeline
  402. PerfectificationTietze
  403. PerfectificationConsequences
  404. KunnethCommutator
  405. KunnethTotal
  406. KunnethCentralProduct
  407. KunnethTensor
  408. KunnethModel
  409. KunnethEquivalence
  410. Kunneth
  411. HomologyConjugation
  412. HNNFamily
  413. HNNCentralLifting
  414. CentralExtensionSplitting
  415. CentralExtensionProjective
  416. SchurKernelQuotient
  417. SchurSurjectivity
  418. HNNSchurSurjectivity
  419. HNNCentralExtension
  420. HNNFamilyTwo
  421. CentralPullbackMaps
  422. HNNCentralTwo
  423. CentralExtensionComparison
  424. HNNSchurKernel
  425. HNNHomology
  426. MitosisHomology
  427. MitosisAbelianization
  428. HomologyAbelianization
  429. MitosisHNNHomology
  430. MitosisSchur
  431. QuotientFiveTerm
  432. SchurQuotientExact
  433. RelatorHomology
  434. RelativeRelationModule
  435. FreeProductSchur
  436. HomologySC
  437. PerfectificationSchur
  438. HomologyConversion
  439. CentralProduct
  440. SemidirectOrbit
  441. FourCentralAction
  442. HostInverse
  443. SignedOverlap
  444. SignedRelative
  445. SignedTietze
  446. FourPacking
  447. FourHostMap
  448. FourCentralWords
  449. FourCentralModel
  450. QuotientKernelTorsion
  451. FourCentralTorsion
  452. SignedCentralComparison
  453. SignedRelationBasis
  454. PackingCentralProduct
  455. FreeAbelianProduct
  456. PackingRelationBasis
  457. BipartiteKernel
  458. BipartiteGraphKernel
  459. CentralGraphQuotient
  460. FourCentralPermutation
  461. FourPackingKernel
  462. StructuralObligations
  463. UniversalGroup.Embedding.PositiveHost.Recovery
  464. UniversalGroup.Embedding.PositiveHost.InputRelators
  465. UniversalGroup.Embedding.PositiveHost.CoreSymmetry
  466. UniversalGroup.Simulator.Core.Symmetry
  467. UniversalGroup.Foundations.HNN.CentralizerMap
  468. UniversalGroup.Simulator.Symmetry.Equivalence
  469. UniversalGroup.Simulator.Symmetry.Intersections
  470. UniversalGroup.Simulator.Codes.LeftIntersection
  471. UniversalGroup.Simulator.Codes.RightAction
  472. UniversalGroup.Simulator.Codes.RightIntersection
  473. UniversalGroup.Simulator.Centralizer
  474. UniversalGroup.Foundations.Amalgam.Conjugated [H]
  475. UniversalGroup.Foundations.Amalgam.Centralizing
  476. UniversalGroup.Host.InputAmalgam
  477. UniversalGroup.Host.EllStage
  478. UniversalGroup.Simulator.Symmetry.CodeIntersections
  479. UniversalGroup.Embedding.PositiveHost.Symmetry
  480. UniversalGroup.Foundations.Amalgam.Restriction
  481. UniversalGroup.Foundations.HNN.CentralizerIntoHNN
  482. UniversalGroup.Host.SymmetrySubgroups
  483. UniversalGroup.Embedding.PositiveHost.HStage
  484. UniversalGroup.Host.InputFreeSubgroup
  485. UniversalGroup.Simulator.Grid
  486. UniversalGroup.Host.EllGrid
  487. UniversalGroup.Host.SymmetryGrid
  488. UniversalGroup.Embedding.PositiveHost.HStageGrid
  489. UniversalGroup.Foundations.HNN.ProductGridHNN
  490. UniversalGroup.Foundations.HNN.Map
  491. UniversalGroup.Embedding.PositiveHost.HGrid
  492. UniversalGroup.Host.AStage
  493. UniversalGroup.Host.InputTriples
  494. UniversalGroup.Host.BStage
  495. UniversalGroup.Embedding.PositiveHost.Model
  496. UniversalGroup.Embedding.PositiveHost.ModelLaws
  497. UniversalGroup.Embedding.PositiveHost.ModelComparison
  498. UniversalGroup.Embedding.PositiveHost.InputEmbedding
  499. UniversalGroup.Preparation.FreeProduct
  500. UniversalGroup.Embedding.PositiveHost.SourceFree
  501. UniversalGroup.Embedding.PositiveHost.SourceQuotient
  502. UniversalGroup.Simulator.Subgroups
  503. UniversalGroup.Embedding.PositiveHost.Source
  504. UniversalGroup.Embedding.ProtectedInput
  505. UniversalGroup.Embedding.ProtectedInput.RowModel
  506. UniversalGroup.Embedding.ProtectedInput.RowProduct
  507. UniversalGroup.Embedding.FactorSwap
  508. UniversalGroup.Embedding.PositiveHost.Target
  509. UniversalGroup.Embedding.AttachingMaps
  510. UniversalGroup.Preparation.Reflections
  511. UniversalGroup.Preparation.Cyclic
  512. UniversalGroup.Foundations.FinitePresentation.Extensions [H]
  513. UniversalGroup.Preparation.Conjugations
  514. UniversalGroup.Foundations.FinitePresentation.Products [H]
  515. UniversalGroup.Preparation.ReflectionStage
  516. UniversalGroup.Preparation.TwoGenerators
  517. UniversalGroup.Preparation.ReflectionInput
  518. UniversalGroup.Foundations.FinitePresentation.Generators [H]
  519. UniversalGroup.Preparation.Positive
  520. UniversalGroup.Embedding.ProtectedInput.MarkedQuotient
  521. UniversalGroup.Embedding.ProtectedInput.ProtectedAction
  522. UniversalGroup.Embedding.ProtectedInput.Theorem
  523. UniversalGroup.Coding.SourceMarker [H]
  524. UniversalGroup.Coding.Triangular
  525. UniversalGroup.Coding.FiniteSource
  526. UniversalGroup.Coding.BooneCollins.Words [H]
  527. UniversalGroup.Coding.BooneCollins.Boundary [H]
  528. UniversalGroup.Coding.BooneCollins.Decoder [H]
  529. UniversalGroup.Coding.BooneCollins.NormalForm [H]
  530. UniversalGroup.Coding.BooneCollins.Reflection [H]
  531. UniversalGroup.Coding.BooneCollins.Compiler [H]
  532. UniversalGroup.Coding.BooneCollins.Transpose [H]
  533. UniversalGroup.Coding.BooneCollins.Long [H]
  534. UniversalGroup.Coding.BooneCollins.Forward [H]
  535. UniversalGroup.Coding.BooneCollins.Theorem [H]
  536. UniversalGroup.Coding.BooneCollins.Rules [H]
  537. UniversalGroup.Coding.Valiev
  538. UniversalGroup.Simulator.Recognition.FiniteRank.Coefficients [H]
  539. UniversalGroup.Simulator.Recognition.BCoefficients
  540. UniversalGroup.Simulator.Core.RecognitionGeometry
  541. UniversalGroup.Simulator.Recognition.ACoefficients
  542. UniversalGroup.Foundations.HNN.TwistedCentralizer [H]
  543. UniversalGroup.Simulator.DModel [H]
  544. UniversalGroup.Simulator.Recognition.FiniteRank.NormalForms [H]
  545. UniversalGroup.Simulator.Recognition.CoefficientTransport
  546. UniversalGroup.Foundations.HNN.ReducedWordPeel [H]
  547. UniversalGroup.Simulator.Recognition.AComparison
  548. UniversalGroup.Simulator.Codes.Cancellation [H]
  549. UniversalGroup.Simulator.Recognition.Prefixes
  550. UniversalGroup.Simulator.Recognition.FactorNormalForms
  551. UniversalGroup.Simulator.Recognition.AIntersection
  552. UniversalGroup.Simulator.Recognition.BIntersection
  553. UniversalGroup.Simulator.Intersections
  554. UniversalGroup.Higman.EffectiveEmbedding.Free [H]
  555. UniversalGroup.Higman.EffectiveEmbedding.HNN [H]
  556. UniversalGroup.Higman.EffectiveEmbedding.Words [H]
  557. UniversalGroup.Higman.EffectiveEmbedding.Presentation [H]
  558. UniversalGroup.Higman.EffectiveEmbedding.Recursive [H]
  559. UniversalGroup.Higman.Benign [H]
  560. UniversalGroup.Higman.PositiveKernel [H]
  561. UniversalGroup.Higman.Diagonal [H]
  562. UniversalGroup.Higman.SignedCover [H]
  563. UniversalGroup.Simulator.Recognition.FiniteRank.Intersection [H]
  564. UniversalGroup.Higman.Simulator.Embedding [H]
  565. UniversalGroup.Higman.Recognizer.MachineInput [H]
  566. UniversalGroup.Higman.Recognizer.Binary [H]
  567. UniversalGroup.Higman.Recognizer.FiniteAlphabet [H]
  568. UniversalGroup.Higman.Recognizer.Triangular [H]
  569. UniversalGroup.Higman.Recognizer.MarkedSource [H]
  570. UniversalGroup.Higman.Recognizer.Code [H]
  571. UniversalGroup.Higman.Recognizer.TriangularRecognizer [H]
  572. UniversalGroup.Higman.Recognizer.CodeRecognizer [H]
  573. UniversalGroup.Higman.Theorem [H]
  574. UniversalGroup.Embedding.Universality
  575. UniversalGroup
  576. Seed
  577. Assembly
  578. SmallPresentation
- 2026-12-01T02:44:39-08:00 Writing port script (scratchpad port.py): copy 578 files -> lean/QuiverMutation/Ren/, rename imports, header, autoImplicit, namespace Ren wrapper; copy LICENSE(S).
- 2026-12-01T02:44:46-08:00 Ported 578 files. Test-building leaf QuiverMutation.Ren.Basic.
- 2026-12-01T02:44:54-08:00 Basic OK (module syntax accepted). Background build of Higman cone -> lean/scratch-REN/build-higman-1.log
- 2026-12-01T02:48:27-08:00 Higman build #1: 13 failing modules. Fixes: FreeGroup.induction_on alt one->C1 (23 files, script); open _root_.Monoid(.CoprodI)/_root_.FreeGroup in the 2 Mathlib-namespace files; beta_reduce after congrArg; drop unknown option respectTransparency.types; Nat.div2_val; Group.FG needs Mathlib.GroupTheory.Finiteness; new Ren/Compat.lean with core lemmas ite_eq_left/right, dite_eq_left/right (Lean>4.30 core).
- 2026-12-01T02:48:41-08:00 Full-cone build #2 (target QuiverMutation.Ren.Main) -> lean/scratch-REN/build-2.log
- 2026-12-01T02:50:59-08:00 Build #2: 27 failing modules, 91 errors. Many = missing transitive Mathlib imports (Fintype (Fin n), Group.FG, Subgroup.zpowers/IsComplement). Decision: new hub Ren/Compat/Imports.lean importing the union of the cone's external Mathlib imports (+Fintype.Basic, Finiteness, Complement), imported first by every ported file (never edit hub later, to avoid full rebuilds). Also mechanically insert 'beta_reduce at h' after single-line 'have h := congrArg (fun ..) ..' (Lean>4.30 beta-reduces have types).
- 2026-12-01T02:58:43-08:00 SEMANTIC DRIFT: Mathlib 4.35 IsMulTorsionFree = 'a^n=b^n with a,b commuting => a=b' (no nontrivial torsion, for groups); our Mathlib's IsMulTorsionFree = unique roots (= their HasUniqueRoots). New Ren/Compat/Torsion.lean: Ren.IsMulTorsionFree (4.35 def, copied), Ren.HasUniqueRoots := _root_.IsMulTorsionFree, bridge instance, of_not_isOfFinOrder, Function.Injective.isMulTorsionFree (Ren ns). Hub imports it so every file sees Ren.IsMulTorsionFree. Dot-notation sites X.isMulTorsionFree rewritten to Function.Injective.isMulTorsionFree (hf := X) (dot notation = named arg, same elaboration).
- 2026-12-01T02:59:26-08:00 Added Compat.lean lemmas (normal_of_le_center, injective_lift_iff, isUnit_natCast_iff_not_dvd_pow, AddMonoid.End.ext, map_commutator_of_surjective, List.Nodup.eq_of_getElem?_eq (root, dot-notation), normalClosure_union, IsFinitelyNormallyGenerated.comap, IsFinitelyPresented.of_surjective/quotient); import added to 66 files using them. Full build #3 -> scratch-REN/build-3.log
- 2026-12-01T03:02:04-08:00 Build #3: 10 failing. FOUND: 'open X' inside namespace Ren resolves only Ren.X once Ren.X exists (resolveNamespace scope = first match). So: (1) compat lemmas moved to ROOT namespace with upstream names (not Ren.X; KLR has none of them); (2) Ren.Function.Injective.isMulTorsionFree renamed Ren.isMulTorsionFree_of_injective (sites rewritten); (3) every 'open Monoid/FreeGroup...' line in Ren files also opens the _root_ version (Ren.Monoid.CoprodI / Ren.FreeGroup exist from the 2 Mathlib-namespace files). Also Ren.pow_eq_one_iff_left (torsion-free version).
- 2026-12-01T03:03:20-08:00 Fixes: FreeGroupCentralizer isMulCommutative_closure arg shape; RibbonCounts simpa->simp at+convert (decidability instances); PriorityForward all_goals after convert; RelationDerivativeExact omit [Group H] on def augmentation (newer Lean drops unused instance vars from defs). Torsion: Commute.eq_of_pow_eq_pow (root), Ren.pow_eq_one_iff_left. Full build #4.
- 2026-12-01T03:16:18-08:00 Edits: beta_reduce inside 'fun x => by rw' (SprayEdgeWeights, DipoleDeletion; port: newer Lean beta-reduces expected types); PairingFaces all_goals rfl; Compat: commutator_sup_right (re-proved), commutator_sup_left, commutator_top_right_eq_bot_iff_le_center, commutator_center_left, Subgroup.map_top, MonoidHom.pi(+_apply,_injective), PresentedGroup.coprodPresentations + FP instances (PresentedGroup finite, Coprod); ite lemmas take {_ : Decidable c} (as core). Torsion: Prod/Pi/Subgroup instances.
- 2026-12-01T03:18:07-08:00 BandPieces simpa split into staged simp only (recursion limit); ConversionWords exponent_perfectCode re-proved (explicit range' list; norm_num timed out). Full build #5.
- 2026-12-01T03:31:18-08:00 Build #5: 16 failing. Fixed: FP compat (IsFinitelyNormallyGenerated abbrev + map/of_FG/bot/comap, finite-group instance), DoubleCoset.eq explicit args, ReflTransGen.mono implicit a b, GordonTorsion (simp -targetLeft_old; explicit instances), commutator identities copied, beta_reduce after 16 multi-line congrArg haves, try on no-goal tactics (Grid, HNNFamilyTwo), convert! -> convert (RelationDerivativeCyclicOld), PairingFacesCounts (simp touched dependent index), RelativeOriginalBands simp only. Equivalence: kernel deterministic timeout at equiv_parameter (profiling). Build #6.
- 2026-12-01T03:36:57-08:00 Build #6: 5 failing. Fixes: beta_reduce in 2 more goals (CentralExtensionSplitting, BoundaryTheorem); new Compat/More.lean (TensorProduct.inductionOn); 'attribute [-simp] Equiv.Perm.iterate_eq_pow' (simp in ours, not upstream; loops with coe_pow) added after 'namespace Ren' in 31 files using ^[ / coe_pow. Equivalence kernel timeout: testing proof restructure. Build #7.
- 2026-12-01T03:40:46-08:00 R1 REACHED: Higman cone (106 modules) builds. Running #print axioms.
- 2026-12-01T03:41:25-08:00 Sent R1 message to main (106 modules, 24,751 lines; axioms standard).
- 2026-12-01T03:42:00-08:00 Build #7: 4 failing. Fixes: Equivalence kernel timeout (replace change by rw [equiv, MulEquiv.trans_apply, subgroupCongr_apply]; file now ~10s); beta_reduce in CentralExtensionComparison; 'beta_reduce' inserted before rw in 14 'fun x => by rw' arg lambdas (newer Lean beta-reduces argument expected types); MatchedVertices all_goals rfl after convert. Build #8.
- 2026-12-01T03:48:28-08:00 Build #8: 5 failing. Fixes: SignedRelative/PerfectificationData factorGroup instances: dropped dsimp (it leaves an id in the instance term blocking instance-transparency unfolding; verified in scratch); new Compat/TorsionAdd.lean (Ren.IsAddTorsionFree new meaning, Ren.HasUniqueDiv := root IsAddTorsionFree, Additive/Multiplicative instances, isAddTorsionFree_of_injective, HasUniqueDiv.of_isTorsionFree); Function.Injective.hasUniqueDiv -> _root_.Function.Injective.isAddTorsionFree (old meaning = HasUniqueDiv); Compat/More: Subgroup.mem_normalizer_iff_map_conj_eq. Draft Ren/Bridge.lean written. Build #9.
- 2026-12-01T04:16:16-08:00 Build #9 killed while SymmetrySubgroups ran >25 min: kernel deterministic timeout in associated_map (profiled: 247 s kernel). Fixed by rewriting coercions before exact (file now 6 s). Also PositiveHost/Symmetry equiv_parameter (same kernel fix as Equivalence), SignedTietze <;> rfl. Build #10.
- 2026-12-01T04:33:04-08:00 Build #10 killed (HStage associated_map same kernel timeout; fixed same way). SignedTietze: rw [← zpow_natCast]; rfl. Norm-route certificates for 3 ξCol words check in 58 s (scratch-REN/CertRen.lean). Build #11.
- 2026-12-01T05:03:57-08:00 HStage: right_base/right_input kernel timeouts (one-shot simp only proofs); replaced with rw chains (file 9 s). Build #11 killed; build #12.
- 2026-12-01T05:15:38-08:00 NOTE: accidentally killed own shell with pgrep -f|xargs kill (pattern matched own command); no damage. Use PIDs only.
- 2026-12-01T05:17:02-08:00 PositiveHost/Model: aGrid abbrev timed out (unifier, 1.6M heartbeats) when elaborated against its stated type; fixed with (e :) ascription (file 70 s). Build #13.
- 2026-12-01T05:19:56-08:00 R2 REACHED: full cone incl. Ren/Main builds (build #13 successful). Building Bridge + QuiverN.
- 2026-12-01T05:22:44-08:00 R3 REACHED: lean/QuiverMutation/Ren/Bridge.lean builds (imports Ren.Main + KLR.Bridge together, so KLR/Ren co-import is clash-free): Tang.ren_undecidable_quiver (Mat 100), Tang.ren_torsionfree_undecidable_quiver (Mat 124).
- 2026-12-01T05:22:44-08:00 R5 REACHED: lean/QuiverMutation/Ren/QuiverN.lean builds: NormRoute.ren_undecidable_quiver40 (Mat 40, NormRoute.undecidable_quiverN) and bonus NormRoute.ren_undecidable_quiver38 (Mat 38, undecidable_quiverN3). Certificate: first 3 ξCol words, WinHyp (hh hRenN) 146 23 by decide +kernel (as NormRoute/Cert.lean).
- 2026-12-01T05:22:44-08:00 R4 REACHED: lean/scratch-REN/Axioms.lean (output in scratch-REN/Axioms.out): all 11 results depend only on [propext, Classical.choice, Quot.sound].
- SUMMARY: 578 ported files (97,877 lines incl. headers) + 5 compat files (Compat.lean, Compat/{Imports,Torsion,TorsionAdd,More}.lean, 691 lines) + Bridge.lean (89) + QuiverN.lean (65). Source-vs-port diff (excluding headers/imports/wrapper lines): 139 files, 410 +/- lines, all in proofs except: def augmentation gets binder {H : Type} (reproduces upstream signature without [Group H]); factorGroup instance bodies (SignedRelative, PerfectificationData) drop dsimp; aGrid body uses (e :). Full diff: lean/scratch-REN/port-diff.txt.
- Edits needed outside Ren/ (not made, per rules): none required. Optional: add QuiverMutation.Ren.{Main,Bridge,QuiverN} to lean/QuiverMutation.lean if the root aggregator should include them (note: aggregator importing KLR too is fine; Bridge already co-imports them).
## 2026-12-01T05:30:19-08:00 New task: Collatz38 (existential computable Collatz quiver on 38 vertices via Ren universal group). Exploring collatzRels/collatzWord/primrec_tgtN3.
- 2026-12-01T05:32:34-08:00 Wrote lean/QuiverMutation/Ren/Collatz38.lean (substW + primrec, primrec_collatzWord, collatz_reduction via universality + choice of generator words, collatz_quiver38 via isTrivial_iff_mutEquivN3 + primrec_tgtN3). Building.
- 2026-12-01T05:33:24-08:00 DONE Collatz38: QuiverMutation.Ren.Collatz38 builds first try (126 lines); NormRoute.collatz_quiver38 : ∃ (src : Mat 38) (tgt : ℕ → Mat 38), IsSkew src ∧ Computable tgt ∧ ∀ n, (∃ k, Collatz.collatz^[k] n = 1) ↔ MutEquiv src (tgt n). Axioms [propext, Classical.choice, Quot.sound] (lean/scratch-REN/AxiomsCollatz38.lean/.out). No new computability infrastructure needed: tgt = tgtN3 (renRelsOfFP P) ξRen ∘ substW w ∘ collatzWord, Primrec by primrec_tgtN3 + primrec_substW (list_flatMap + dom_finite) + primrec_collatzWord (nat_rec₁ replicate + list_append/cons).
