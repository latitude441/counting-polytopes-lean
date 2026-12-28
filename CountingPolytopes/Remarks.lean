/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CountingPolytopes.Remarks.CountLaws
import CountingPolytopes.Remarks.DimsFourToSeven
import CountingPolytopes.Remarks.DirectSum
import CountingPolytopes.Remarks.Display12
import CountingPolytopes.Remarks.Duals
import CountingPolytopes.Remarks.ExcessSentences
import CountingPolytopes.Remarks.FacetBound
import CountingPolytopes.Remarks.FacetNumber
import CountingPolytopes.Remarks.FiveFactors
import CountingPolytopes.Remarks.FiveValues
import CountingPolytopes.Remarks.FiveValuesA
import CountingPolytopes.Remarks.FiveValuesB
import CountingPolytopes.Remarks.FiveValuesC
import CountingPolytopes.Remarks.FiveValuesD
import CountingPolytopes.Remarks.FiveValuesE
import CountingPolytopes.Remarks.ForcedVectors
import CountingPolytopes.Remarks.FrameVertices
import CountingPolytopes.Remarks.FromEight
import CountingPolytopes.Remarks.GivenField.GivenFieldCount
import CountingPolytopes.Remarks.GivenField.OddFieldCount
import CountingPolytopes.Remarks.GivenLeastField
import CountingPolytopes.Remarks.HubAppendix
import CountingPolytopes.Remarks.HubFieldAllDimensions
import CountingPolytopes.Remarks.HubFieldDegree
import CountingPolytopes.Remarks.HubFieldElimination
import CountingPolytopes.Remarks.HubLeastField
import CountingPolytopes.Remarks.HubPrinted
import CountingPolytopes.Remarks.HubSteps
import CountingPolytopes.Remarks.HubStepsThreeFour
import CountingPolytopes.Remarks.HubStepsThreeToSix
import CountingPolytopes.Remarks.HubStepsTogether
import CountingPolytopes.Remarks.HubZeros
import CountingPolytopes.Remarks.Incidences
import CountingPolytopes.Remarks.IncidencesA
import CountingPolytopes.Remarks.IncidencesB
import CountingPolytopes.Remarks.IncidencesC
import CountingPolytopes.Remarks.IncidencesD
import CountingPolytopes.Remarks.IncidencesE
import CountingPolytopes.Remarks.IncidencesF
import CountingPolytopes.Remarks.IncidencesG
import CountingPolytopes.Remarks.IncidencesH
import CountingPolytopes.Remarks.LabelledTypes
import CountingPolytopes.Remarks.LargeFieldTypes
import CountingPolytopes.Remarks.LargeFields
import CountingPolytopes.Remarks.LastTwoForms
import CountingPolytopes.Remarks.LeastField
import CountingPolytopes.Remarks.Limits
import CountingPolytopes.Remarks.ManyFacets
import CountingPolytopes.Remarks.MovingVertices
import CountingPolytopes.Remarks.NoCommonFactor
import CountingPolytopes.Remarks.NonrationalExamples
import CountingPolytopes.Remarks.NotInscribed
import CountingPolytopes.Remarks.ObjectsTwentyOne
import CountingPolytopes.Remarks.OneField
import CountingPolytopes.Remarks.OneLeastField
import CountingPolytopes.Remarks.OneSolutionText
import CountingPolytopes.Remarks.ParameterCount
import CountingPolytopes.Remarks.PathVector
import CountingPolytopes.Remarks.PatternRules
import CountingPolytopes.Remarks.PolynomialsR
import CountingPolytopes.Remarks.ProductDual
import CountingPolytopes.Remarks.ProductsMissExcess
import CountingPolytopes.Remarks.PropertySign
import CountingPolytopes.Remarks.PropertySignTerms
import CountingPolytopes.Remarks.RuleOfFour
import CountingPolytopes.Remarks.RuleOfFourA
import CountingPolytopes.Remarks.RuleOfFourB
import CountingPolytopes.Remarks.SameFlags
import CountingPolytopes.Remarks.SecondConstruction
import CountingPolytopes.Remarks.SecondOrder
import CountingPolytopes.Remarks.SimplexExcess
import CountingPolytopes.Remarks.SimplexSum
import CountingPolytopes.Remarks.SimplicialBase
import CountingPolytopes.Remarks.SimplicialCore
import CountingPolytopes.Remarks.SimplicialCount
import CountingPolytopes.Remarks.SimplicialMain
import CountingPolytopes.Remarks.SimplicialPolygons
import CountingPolytopes.Remarks.SimplicialTypes
import CountingPolytopes.Remarks.SixNewVertex
import CountingPolytopes.Remarks.SixNumbersPrinted
import CountingPolytopes.Remarks.SlackIdealsNotToric
import CountingPolytopes.Remarks.SlackLargeFields
import CountingPolytopes.Remarks.SmallRemarks
import CountingPolytopes.Remarks.StepOrder
import CountingPolytopes.Remarks.SumPrinted
import CountingPolytopes.Remarks.TableBounds
import CountingPolytopes.Remarks.TableObjects
import CountingPolytopes.Remarks.ToricRational
import CountingPolytopes.Remarks.TypeBounds
import CountingPolytopes.Remarks.VertexSum

/-!
# The remarks: all modules of the folder `Remarks/`

This file only imports. Each module has Lean theorems for claims in the text of the paper, for Propositions 7.3, 9.9, 9.10, 9.11, 5.6, 5.8, 5.10, 9.13 and 6.1, Lemma 9.12 and Theorems 5.7, 5.9, 5.11 and 6.2, or steps of their proofs. The first comment of a module names the printed text, gives a hand proof, and lists the differences.

HAND PROOF. There is no argument in this file, because it has no declaration. The hand proof of each statement is in the comment of the module that proves it.

FIDELITY. This file states no printed result. The comment of each module says which printed text its theorems state and how they differ from it.
-/
