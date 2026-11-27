/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
-- Paper 2, "The five equations" (draft 12): the files of its results, its own and those of
-- the book results it rests on. `lake build Paper2` builds these and what they import, and
-- nothing else.
import MindFormal.Chapters.Ch02
import MindFormal.Chapters.Ch02.A630NativeMargins.Arrivals
import MindFormal.Chapters.Ch02.A630NativeMargins.Conjunction
import MindFormal.Chapters.Ch02.A630NativeMargins.Counts
import MindFormal.Chapters.Ch02.A695LearningValue.ActivityMean
import MindFormal.Chapters.Ch02.A771GlobalWellPosed.Clauses
import MindFormal.Chapters.Ch03
import MindFormal.Chapters.Ch03.A630MenuSearch.Calibration
import MindFormal.Chapters.Ch03.A630MenuSearch.Menu
import MindFormal.Chapters.Ch03.A630MenuSearch.Paths
import MindFormal.Chapters.Ch04
import MindFormal.Chapters.Ch05
import MindFormal.Chapters.Ch05.A695LearningValue.Holding
import MindFormal.Chapters.Ch06
import MindFormal.Chapters.Ch06.A699Shared.ContinuingAwareness
import MindFormal.Chapters.Ch06.A724PassageConsumers.MeanExponents
import MindFormal.Chapters.Ch06.A739PassageEvaluation.Passage
import MindFormal.Chapters.Ch06.A753ReadRepairs.Passage
import MindFormal.Chapters.Ch07
import MindFormal.Chapters.Ch07.A595Carried.Preparations
import MindFormal.Chapters.Ch07.A595Carried.Reciprocity
import MindFormal.Chapters.Ch07.A595Carried.Stationary
import MindFormal.Chapters.Ch07.A695LearningValue.Map
import MindFormal.Chapters.Ch07.A695LearningValue.SpacingRecall
import MindFormal.Chapters.Ch07.A695LearningValue.ThresholdPopulation
import MindFormal.Chapters.Ch07.A699Shared.GradientCorner
import MindFormal.Chapters.Ch07.A716RecallConsumers.Competition
import MindFormal.Chapters.Ch07.A716RecallConsumers.Forgetting
import MindFormal.Chapters.Ch07.A716RecallConsumers.Learning
import MindFormal.Chapters.Ch07.A716RecallConsumers.OrderedNativeProbe
import MindFormal.Chapters.Ch07.A716RecallConsumers.PairedProbe
import MindFormal.Chapters.Ch07.A760RecallComparison.Recall
import MindFormal.Chapters.Ch07.A775KilledProbe.Recall
import MindFormal.Chapters.Ch07Concepts
import MindFormal.Chapters.Ch08
import MindFormal.Chapters.Ch08.A695LearningValue.AttentionHistories
import MindFormal.Chapters.Ch08.A695LearningValue.NativeMean
import MindFormal.Chapters.CountableContinuationRepair.SharpCorridor
import MindFormal.Chapters.CountableContinuationRepair.ValueTemplates
import MindFormal.Chapters.GivenHistoryRecords.Practice
import MindFormal.Chapters.Unplaced.A1029AttentionTiming.Clauses
import MindFormal.Chapters.Unplaced.A1043LongRunAttention.Clauses
import MindFormal.Chapters.Unplaced.A1046GeneralNoiseAttention.Clauses
import MindFormal.Chapters.Unplaced.A1059GeneralNoiseLongRun.Clauses
import MindFormal.Chapters.Unplaced.A1608PoolSharpness
import MindFormal.Chapters.Unplaced.A1626RecallRestart
import MindFormal.Chapters.Unplaced.A1647OwnNoiseCover
import MindFormal.Chapters.Unplaced.A1648OwnNoiseOmission
import MindFormal.Chapters.Unplaced.A946ReadAlgebra.Reference
import MindFormal.Chapters.Unplaced.A946ScalarBridge.BridgeFull
import MindFormal.Equations.FirstCrossing
