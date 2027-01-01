/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.CountLaws
public import CountingPolytopes.Remarks.DimsFourToSeven
public import CountingPolytopes.Remarks.DirectSum
public import CountingPolytopes.Remarks.Display12
public import CountingPolytopes.Remarks.Duals
public import CountingPolytopes.Remarks.ExcessSentences
public import CountingPolytopes.Remarks.FacetBound
public import CountingPolytopes.Remarks.FacetNumber
public import CountingPolytopes.Remarks.FiveFactors
public import CountingPolytopes.Remarks.FiveValues
public import CountingPolytopes.Remarks.FiveValuesA
public import CountingPolytopes.Remarks.FiveValuesB
public import CountingPolytopes.Remarks.FiveValuesC
public import CountingPolytopes.Remarks.FiveValuesD
public import CountingPolytopes.Remarks.FiveValuesE
public import CountingPolytopes.Remarks.ForcedVectors
public import CountingPolytopes.Remarks.FrameVertices
public import CountingPolytopes.Remarks.FromEight
public import CountingPolytopes.Remarks.GivenField.GivenFieldCount
public import CountingPolytopes.Remarks.GivenField.OddFieldCount
public import CountingPolytopes.Remarks.GivenLeastField
public import CountingPolytopes.Remarks.HubAppendix
public import CountingPolytopes.Remarks.HubFieldAllDimensions
public import CountingPolytopes.Remarks.HubFieldDegree
public import CountingPolytopes.Remarks.HubFieldElimination
public import CountingPolytopes.Remarks.HubLeastField
public import CountingPolytopes.Remarks.HubPrinted
public import CountingPolytopes.Remarks.HubSteps
public import CountingPolytopes.Remarks.HubStepsThreeFour
public import CountingPolytopes.Remarks.HubStepsThreeToSix
public import CountingPolytopes.Remarks.HubStepsTogether
public import CountingPolytopes.Remarks.HubZeros
public import CountingPolytopes.Remarks.Incidences
public import CountingPolytopes.Remarks.IncidencesA
public import CountingPolytopes.Remarks.IncidencesB
public import CountingPolytopes.Remarks.IncidencesC
public import CountingPolytopes.Remarks.IncidencesD
public import CountingPolytopes.Remarks.IncidencesE
public import CountingPolytopes.Remarks.IncidencesF
public import CountingPolytopes.Remarks.IncidencesG
public import CountingPolytopes.Remarks.IncidencesH
public import CountingPolytopes.Remarks.LabelledTypes
public import CountingPolytopes.Remarks.LargeFieldTypes
public import CountingPolytopes.Remarks.LargeFields
public import CountingPolytopes.Remarks.LastTwoForms
public import CountingPolytopes.Remarks.LeastField
public import CountingPolytopes.Remarks.Limits
public import CountingPolytopes.Remarks.ManyFacets
public import CountingPolytopes.Remarks.MovingVertices
public import CountingPolytopes.Remarks.NoCommonFactor
public import CountingPolytopes.Remarks.NonrationalExamples
public import CountingPolytopes.Remarks.NotInscribed
public import CountingPolytopes.Remarks.ObjectsTwentyOne
public import CountingPolytopes.Remarks.OneField
public import CountingPolytopes.Remarks.OneLeastField
public import CountingPolytopes.Remarks.OneSolutionText
public import CountingPolytopes.Remarks.ParameterCount
public import CountingPolytopes.Remarks.PathVector
public import CountingPolytopes.Remarks.PatternRules
public import CountingPolytopes.Remarks.PolynomialsR
public import CountingPolytopes.Remarks.ProductDual
public import CountingPolytopes.Remarks.ProductsMissExcess
public import CountingPolytopes.Remarks.PropertySign
public import CountingPolytopes.Remarks.PropertySignTerms
public import CountingPolytopes.Remarks.RuleOfFour
public import CountingPolytopes.Remarks.RuleOfFourA
public import CountingPolytopes.Remarks.RuleOfFourB
public import CountingPolytopes.Remarks.SameFlags
public import CountingPolytopes.Remarks.SecondConstruction
public import CountingPolytopes.Remarks.SecondOrder
public import CountingPolytopes.Remarks.SimplexExcess
public import CountingPolytopes.Remarks.SimplexSum
public import CountingPolytopes.Remarks.SimplicialBase
public import CountingPolytopes.Remarks.SimplicialCore
public import CountingPolytopes.Remarks.SimplicialCount
public import CountingPolytopes.Remarks.SimplicialMain
public import CountingPolytopes.Remarks.SimplicialPolygons
public import CountingPolytopes.Remarks.SimplicialTypes
public import CountingPolytopes.Remarks.SixNewVertex
public import CountingPolytopes.Remarks.SixNumbersPrinted
public import CountingPolytopes.Remarks.SlackIdealsNotToric
public import CountingPolytopes.Remarks.SlackLargeFields
public import CountingPolytopes.Remarks.SmallRemarks
public import CountingPolytopes.Remarks.StepOrder
public import CountingPolytopes.Remarks.SumPrinted
public import CountingPolytopes.Remarks.TableBounds
public import CountingPolytopes.Remarks.TableObjects
public import CountingPolytopes.Remarks.ToricRational
public import CountingPolytopes.Remarks.TypeBounds
public import CountingPolytopes.Remarks.VertexSum

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The remarks: all modules of the folder `Remarks/`

This file only imports. Each module has Lean theorems for claims in the text of the paper, for Propositions 7.3, 9.9, 9.10, 9.11, 5.6, 5.8, 5.10, 9.13 and 6.1, Lemma 9.12 and Theorems 5.7, 5.9, 5.11 and 6.2, or steps of their proofs. The first comment of a module names the printed text, gives a hand proof, and lists the differences.

HAND PROOF. There is no argument in this file, because it has no declaration. The hand proof of each statement is in the comment of the module that proves it.

FIDELITY. This file states no printed result. The comment of each module says which printed text its theorems state and how they differ from it.
-/
