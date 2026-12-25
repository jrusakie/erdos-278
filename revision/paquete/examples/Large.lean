import Frontier.Hybrid.Work

/-! Scale up the private parts while leaving just seven low cells. -/
namespace Sample
open Frontier
def q := 210 * 10^20
def k := q+1
def u := 2*q+1
def v := 3*q+1
def rows : List ℕ := [6*k-1,10*u-1,28*v-1]

def trial :=
  let d := 7
  let L := Hybrid.results (n := Nat.succ) Nat.succ_pos rows d
  let score (e : Entry ℕ) := ((List.range d).map e.vec).sum
  let minimize (a b : Entry ℕ) := if score a ≤ score b then a else b
  let opt := L.foldl minimize (L.headD ⟨fun _ => 0,fun _ => 0⟩)
  (L.length,score opt,rows.map fun i => opt.lab i % i.succ)
end Sample

def main : IO Unit := do
  let (width,holes,labels) := Sample.trial
  IO.println s!"{width}"
  IO.println s!"{holes}"
  IO.println s!"{labels}"
