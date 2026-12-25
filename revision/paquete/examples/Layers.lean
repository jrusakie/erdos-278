import Frontier.Layered.Equal
open Frontier
def ex (l : List ℕ) (d : ℕ) :=
  let rows := l.map Nat.pred
  let sol := Layered.results (n := Nat.succ) Nat.succ_pos rows d
  (rows.map (Glue.lock Nat.succ rows.toFinset d),
    sol.map fun e => ((List.range d).map e.vec,rows.map fun i => e.lab i % i.succ))
#eval ex [3,9,6] 2
#eval ex [6,10,28] 7
#eval ex [2,3,6] 3
#eval ex [] 1
#eval ex [1] 1

