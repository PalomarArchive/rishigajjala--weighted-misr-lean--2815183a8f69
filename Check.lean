module

public import Solution

@[expose] public section

/-! First check the five results in the Palomar comparison. -/
#check Article.modified_table
#check Article.guillotine_bounds
#check Article.ordinary_dp
#check Article.clique_lp
#check Article.fractional_coloring
#print axioms Article.modified_table
#print axioms Article.guillotine_bounds
#print axioms Article.ordinary_dp
#print axioms Article.clique_lp
#print axioms Article.fractional_coloring

open MWISR

#check (tableCertified : Approximation tableAlgorithm)
#check (interiorTableCertified : InteriorApproximation interiorTableAlgorithm)
#check (tableEnumerationCertified : Enumeration tableAlgorithm tableEnumeration)
#check (medianCertified : Approximation medianAlgorithm)
#check (medianRankedCertified : Approximation medianRankedAlgorithm)
#check (medianInteriorCertified : InteriorApproximation medianInteriorAlgorithm)
#check (medianEnumerationCertified : Enumeration medianAlgorithm GridMW.LineCover.traced)
#check (certified : Approximation algorithm)
#check (lpCertified : LPApproximation lpAlgorithm)
#check (solveWeightedGap : WeightedGap)
#check (solveFractionalCover : FractionalCover)
#check (solveFractionalColoring : FractionalColoring)
#check (interiorCertified : InteriorApproximation interiorAlgorithm)
#check (interiorLPCertified : InteriorLPApproximation interiorLPAlgorithm)
#check (rankedCertified : Approximation rankedAlgorithm)
#check (rankedLPCertified : LPApproximation rankedLPAlgorithm)
#check (integerGridCertified : Approximation integerGridAlgorithm)
#check (enumerationCertified : Enumeration algorithm Growth.traced)
#check (integerEnumerationCertified : Enumeration integerGridAlgorithm GridMW.Points.traced)

section
open Guillotine
#check (Guillotine.logStarCertified : LogStarBound best)
#check (Guillotine.closedBestCertified : ClosedDP closedBest)
#check (Guillotine.closedRatioCertified : ClosedRatio closedBest)
#check (Guillotine.strictOptimalLoss : StrictExample best)
#check (Guillotine.partition : PartitionTheorem)
#check (Guillotine.weighted : WeightTheorem)
#check (Guillotine.bestCertified : GuillDP best)
#check (Guillotine.ratioCertified : GuillRatio best)
#check (Guillotine.optimalLoss : TightExample best)
#check (Guillotine.sharp : Sharpness)
#check (Guillotine.coloring : ColoringTheorem)
end

-- Every checked statement should use only the standard axioms.
#print axioms MWISR.tableCertified
#print axioms MWISR.interiorTableCertified
#print axioms MWISR.tableEnumerationCertified
#print axioms MWISR.medianCertified
#print axioms MWISR.medianRankedCertified
#print axioms MWISR.medianInteriorCertified
#print axioms MWISR.medianEnumerationCertified
#print axioms MWISR.certified
#print axioms MWISR.lpCertified
#print axioms MWISR.solveWeightedGap
#print axioms MWISR.solveFractionalCover
#print axioms MWISR.solveFractionalColoring
#print axioms MWISR.interiorCertified
#print axioms MWISR.interiorLPCertified
#print axioms MWISR.rankedCertified
#print axioms MWISR.rankedLPCertified
#print axioms MWISR.integerGridCertified
#print axioms MWISR.enumerationCertified
#print axioms MWISR.integerEnumerationCertified

#print axioms MWISR.tabulatedLocal_eq
#print axioms MWISR.tableUpdates
#print axioms MWISR.tableOrder
#print axioms Guillotine.logStar_le
#print axioms Guillotine.closedLogStar
#print axioms Guillotine.closedBest_direct
#print axioms Guillotine.StrictRank.sep_iff
#print axioms Guillotine.StrictRank.colors_iff
#print axioms Guillotine.logStarCertified
#print axioms Guillotine.closedBestCertified
#print axioms Guillotine.closedRatioCertified
#print axioms Guillotine.strictOptimalLoss
#print axioms Guillotine.partition
#print axioms Guillotine.weighted
#print axioms Guillotine.bestCertified
#print axioms Guillotine.ratioCertified
#print axioms Guillotine.optimalLoss
#print axioms Guillotine.sharp
#print axioms Guillotine.coloring
#print axioms Guillotine.GridDP.grid_card
#print axioms Guillotine.GridDP.total_menu_card
#print axioms GridMW.LineCover.bound
#print axioms GridMW.LineCover.bit_bound
#print axioms MWISR.sameOrderMedian
#print axioms MWISR.OpenInput.SameOrder.outputs
#print axioms MWISR.PackingLP.solve_count
#print axioms MWISR.PackingLP.precision
#print axioms MWISR.PackingLP.score_precision
#print axioms MWISR.LPShare.Encoding.compare
#print axioms GridMW.WeightBits.polynomial_binary
#print axioms GridMW.WeightBits.visit_polynomial
#print axioms GridMW.WeightBits.integer_grid
#print axioms GridMW.WeightBits.build_coordinates
#print axioms GridMW.WeightBits.block_coordinates
