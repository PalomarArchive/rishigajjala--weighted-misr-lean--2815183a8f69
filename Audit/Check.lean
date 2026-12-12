module

public import Audit.CutoffTest
public import Audit.Clique
public import Audit.Control
public import Audit.Counts
public import Audit.Ranking

@[expose] public section

/-!
These checks use the independent definitions for the mathematical statements.
See Audit/Paper.lean for the paper-side definitions and statements.
-/
open Article

#check Article.Control.table_can_lose
#check (theorem1 : Theorem1 table)
#check (theorem2 : Theorem2 Guillotine.logStar)
#check (theorem3 : Theorem3 rounded)
#check (corollary33 : FractionalColoring)
#check (exact_policy : ExactDP dp)
#check exact_untied
#check Tie.one_tie
#check Tie.different_optima
#check original_lp
#check Control.counterTest
#check Work.bracket
#check Minimal.small
#check Ranking.example_score
#check Ranking.score

#print axioms Article.Control.table_can_lose
#print axioms Article.theorem1
#print axioms Article.theorem2
#print axioms Article.theorem3
#print axioms Article.corollary33
#print axioms Article.exact_policy
#print axioms Article.exact_untied
#print axioms Article.optimum_order
#print axioms Article.axis_iff
#print axioms Article.packed_iff
#print axioms Article.attain_opt
#print axioms Article.attain_optg
#print axioms Article.attain_lp
#print axioms Article.original_lp
#print axioms Article.feasible_iff
#print axioms Article.helly
#print axioms Article.threshold
#print axioms Article.sharp
#print axioms Article.interiorCount
#print axioms Article.Control.counterTest
#print axioms Article.Work.pass
#print axioms Article.Work.global
#print axioms Article.Work.bracket
#print axioms Article.Minimal.small
#print axioms Article.Ranking.tests
#print axioms Article.Ranking.cuts
#print axioms Article.Ranking.score
#print axioms Article.Ranking.example_score
#print axioms Article.Tie.proper
#print axioms Article.Tie.disjoint
#print axioms Article.Tie.one_tie
#print axioms Article.Tie.no_strict_tree
#print axioms Article.Tie.different_optima
#print axioms MWISR.tableEnumerationCertified
#print axioms MWISR.anyOptimum
#print axioms MWISR.PackingLP.solve_count
#print axioms MWISR.PackingLP.score_precision
