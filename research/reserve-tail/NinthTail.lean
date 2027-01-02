import NineMargin
namespace CarryNinth
set_option maxRecDepth 65536
set_option maxHeartbeats 96000000

/-- Sufficient condition of ReserveTail.plan for both historical boxes. -/
theorem ninth_tail_budget : ∀ s : Fin 2,
    (∑ i, (vQ s i)^2 / (wQ s i * (cQ s - targetQ s))) / (1/2) +
    (∑ i : Fin 8, (1:ℚ)/(4*(i.val+1:ℚ)*(i.val+2:ℚ))) ≤ 2/5 := by decide +kernel

/-- Last two old directions carry over 99.99% of the normalized box cost. -/
theorem edge_check : ∀ s : Fin 2,
    9999 * (∑ i, (vQ s i)^2 / wQ s i) <
      10000 * ((vQ s 6)^2 / wQ s 6 + (vQ s 7)^2 / wQ s 7) := by decide +kernel

end CarryNinth
#print axioms CarryNinth.ninth_tail_budget
#print axioms CarryNinth.edge_check
